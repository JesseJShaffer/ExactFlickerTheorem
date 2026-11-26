module

public import Goldbach.OtherLocalLawsAndLimits
public import Goldbach.Research.CubicSpecies
public import Goldbach.Research.PrimorialContinuation

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.OffsetTimingReciprocalWave

@[expose] public section

open LimitsAndBounds.GPFownershipRules
open limits.PrimeToPrimeComplementRelationships (GoldbachPrimePair)
open LimitsAndBounds.Shield_AntiShield.AntiShieldCountercaseCover (ResidualMidpoint)

/-!
# Offset timing on a cube-screened carrier

Upper mirrors have least prime factor above `z` and lie below `(z+1)^3`.
Each composite mirror has precisely one prime divisor whose square is at most
the mirror. The H1–H4 counts partition the strikes, including square
mirrors. Strict surplus on the lower-prime carrier is the open Goldbach premise.
The final section checks finite audit rows and explicit pairs.
-/

private theorem card_filter_add_card_filter_not {α : Type*} [DecidableEq α]
    (s : Finset α) (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter (fun x => ¬ p x)).card = s.card := by
  have hsub : s.filter p ⊆ s := Finset.filter_subset p s
  have hsdiff : s \ s.filter p = s.filter (fun x => ¬ p x) := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_filter, not_and]
    exact ⟨fun ⟨hx, hnp⟩ => ⟨hx, hnp hx⟩, fun ⟨hx, hnp⟩ => ⟨hx, fun _ => hnp⟩⟩
  have hcard := Finset.card_sdiff_add_card_eq_card hsub
  rw [hsdiff, Nat.add_comm] at hcard
  exact hcard

private theorem sum_filter_add_sum_filter_not_nat
    (s : Finset ℕ) (p : ℕ → Prop) [DecidablePred p] (f : ℕ → ℕ) :
    (∑ x ∈ s.filter p, f x) + (∑ x ∈ s.filter (fun x => ¬ p x), f x) = ∑ x ∈ s, f x := by
  have hdisj : Disjoint (s.filter p) (s.filter (fun x => ¬ p x)) := by
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    exact (Finset.mem_filter.mp hx₂).2 (Finset.mem_filter.mp hx₁).2
  have hunion : s.filter p ∪ s.filter (fun x => ¬ p x) = s := by
    ext x
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
    · intro hx
      by_cases hp : p x
      · exact Or.inl ⟨hx, hp⟩
      · exact Or.inr ⟨hx, hp⟩
  rw [← Finset.sum_union hdisj, hunion]

/-! ## 2. Deterministic `[2, M] -> [1, M^2]` Exact-Species Peeling -/

/-- Any integer `2 ≤ n ≤ M^2` with no prime divisor `≤ M` is unconditionally prime. -/
theorem prime_of_no_prime_dvd_le_of_le_sq {M n : ℕ} (hn : 2 ≤ n) (hle : n ≤ M ^ 2)
    (hclear : ∀ p : ℕ, Nat.Prime p → p ≤ M → ¬ p ∣ n) : Nat.Prime n := by
  by_contra hcomp
  have hp : Nat.Prime n.minFac := Nat.minFac_prime (by linarith)
  have hsq : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self (by linarith) hcomp
  have hleM : n.minFac ≤ M := by
    by_contra hgt
    have h1 : M + 1 ≤ n.minFac := Nat.succ_le_of_lt (lt_of_not_ge hgt)
    have h2 : (M + 1) ^ 2 ≤ n.minFac ^ 2 := Nat.pow_le_pow_left h1 2
    nlinarith
  exact hclear n.minFac hp hleM (Nat.minFac_dvd n)

/-- Peeling all prime powers `≤ M` from any `n ≤ M^2` leaves cofactor `c = 1` or a single prime. -/
theorem peeled_cofactor_one_or_prime {M n d c : ℕ} (hn : n ≤ M ^ 2) (hd : 1 ≤ d)
    (hc : 1 ≤ c) (hfac : n = d * c)
    (hclear : ∀ p : ℕ, Nat.Prime p → p ≤ M → ¬ p ∣ c) : c = 1 ∨ Nat.Prime c := by
  rcases eq_or_lt_of_le hc with h1 | hgt1
  · exact Or.inl h1.symm
  · right
    have hcle : c ≤ M ^ 2 := by
      have h1 : c ≤ d * c := by nlinarith
      linarith
    exact prime_of_no_prime_dvd_le_of_le_sq (Nat.succ_le_of_lt hgt1) hcle hclear

/-! ## 3. Shifting `E_sync + {0, 2, 4}` Cascade & `100%` Owner Escape -/

/-- Nearest `6`-synchronized cascade anchor at or below `E`. -/
def syncAnchorMod6 (E : ℕ) : ℕ :=
  E - E % 6

/-- Every even `E` splits into a `6`-synchronized anchor plus a shift `δ ∈ {0, 2, 4}`. -/
theorem even_eq_syncAnchorMod6_add_delta {E : ℕ} (hE : E % 2 = 0) :
    syncAnchorMod6 E % 6 = 0 ∧
    syncAnchorMod6 E + E % 6 = E ∧
    (E % 6 = 0 ∨ E % 6 = 2 ∨ E % 6 = 4) := by
  have hdiv : 6 * (E / 6) + E % 6 = E := Nat.div_add_mod E 6
  have hsync : syncAnchorMod6 E = 6 * (E / 6) :=
    Nat.sub_eq_of_eq_add hdiv.symm
  have hmod6 : syncAnchorMod6 E % 6 = 0 := by
    rw [hsync]
    exact Nat.mul_mod_right 6 (E / 6)
  have hadd : syncAnchorMod6 E + E % 6 = E := by
    rw [hsync]
    exact hdiv
  have hlt : E % 6 < 6 := Nat.mod_lt E (by norm_num)
  have hmod2 : (E % 6) % 2 = 0 := by
    rw [Nat.mod_mod_of_dvd E (show 2 ∣ 6 by norm_num)]
    exact hE
  have hcases : E % 6 = 0 ∨ E % 6 = 2 ∨ E % 6 = 4 := by
    generalize hr : E % 6 = r at hlt hmod2 ⊢
    interval_cases r
    · exact Or.inl rfl
    · norm_num at hmod2
    · exact Or.inr (Or.inl rfl)
    · norm_num at hmod2
    · exact Or.inr (Or.inr rfl)
    · norm_num at hmod2
  exact ⟨hmod6, hadd, hcases⟩

/-- Unconditional `100%` owner escape on `+2` shifts of any odd mirror `U`. -/
theorem odd_coprime_add_two {U : ℕ} (hU : U % 2 = 1) : Nat.Coprime U (U + 2) := by
  by_contra h
  obtain ⟨p, hp, hpU, hpU2⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
  have hp2 : p ∣ 2 := (Nat.dvd_add_right hpU).mp hpU2
  have hpeq : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hp2
  subst hpeq
  obtain ⟨k, hk⟩ := hpU
  have h0 : U % 2 = 0 := by rw [hk]; exact Nat.mul_mod_right 2 k
  linarith

/-- Unconditional `100%` owner escape on `+4` shifts of any odd mirror `U`. -/
theorem odd_coprime_add_four {U : ℕ} (hU : U % 2 = 1) : Nat.Coprime U (U + 4) := by
  by_contra h
  obtain ⟨p, hp, hpU, hpU4⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
  have hp4 : p ∣ 2 * 2 := (Nat.dvd_add_right hpU).mp hpU4
  have hp2 : p ∣ 2 := (hp.dvd_mul.mp hp4).elim id id
  have hpeq : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hp2
  subst hpeq
  obtain ⟨k, hk⟩ := hpU
  have h0 : U % 2 = 0 := by rw [hk]; exact Nat.mul_mod_right 2 k
  linarith

/-- For any even anchor `E₀`, odd lower prime `p ≤ E₀`, and shift `δ ∈ {2, 4}`,
    the old mirror `E₀ - p` and shifted mirror `E₀ + δ - p` share zero prime owners. -/
theorem shifting_cascade_owner_escape {E₀ p δ : ℕ} (hE₀ : E₀ % 2 = 0) (hp : p % 2 = 1)
    (hle : p ≤ E₀) (hδ : δ = 2 ∨ δ = 4) : Nat.Coprime (E₀ - p) (E₀ + δ - p) := by
  have hUodd : (E₀ - p) % 2 = 1 := by
    have hlt2 : (E₀ - p) % 2 < 2 := Nat.mod_lt _ (by norm_num)
    by_contra hne
    have hzero : (E₀ - p) % 2 = 0 := by
      generalize hr : (E₀ - p) % 2 = r at hlt2 hne
      interval_cases r
      · rfl
      · exact False.elim (hne rfl)
    have hsum : (E₀ - p) + p = E₀ := Nat.sub_add_cancel hle
    have hmod : ((E₀ - p) + p) % 2 = 1 := by
      rw [Nat.add_mod, hzero, hp]
    rw [hsum] at hmod
    linarith
  have hshift : E₀ + δ - p = (E₀ - p) + δ := by
    apply Nat.sub_eq_of_eq_add
    have hsum : (E₀ - p) + p = E₀ := Nat.sub_add_cancel hle
    linarith
  rw [hshift]
  rcases hδ with rfl | rfl
  · exact odd_coprime_add_two hUodd
  · exact odd_coprime_add_four hUodd

/-! ## 4. Pseudoprime Offset Timing (`d^2 <= U`) & Zero-Slack Identity -/

/-- The Hard Middle prime alphabet `(z, floor(sqrt(E))]`. -/
def hardMiddlePrimes (E z : ℕ) : Finset ℕ :=
  (Finset.Icc (z + 1) E.sqrt).filter Nat.Prime

/-- Offset-timed composite fiber (`d ∣ u ∧ d^2 ≤ u`) on an upper carrier `U_clear`. -/
def offsetTimedFiber (U_clear : Finset ℕ) (d : ℕ) : Finset ℕ :=
  U_clear.filter (fun u => d ∣ u ∧ d ^ 2 ≤ u)

/-- Raw divisor fiber (`d ∣ u`, without birth-horizon timing) on `U_clear`. -/
def rawDivisorFiber (U_clear : Finset ℕ) (d : ℕ) : Finset ℕ :=
  U_clear.filter (fun u => d ∣ u)

/-- Eliminated near-square GPF double-hits (`d ∣ u ∧ u < d^2`). -/
def eliminatedGpfFiber (U_clear : Finset ℕ) (d : ℕ) : Finset ℕ :=
  U_clear.filter (fun u => d ∣ u ∧ u < d ^ 2)

theorem subcubic_semiprime_factorization {z u E : ℕ}
    (hu2 : 2 ≤ u) (hrough : z < u.minFac) (huE : u ≤ E) (hcube : E < (z + 1) ^ 3)
    (hcomp : ¬ Nat.Prime u) :
    ∃ p r : ℕ, Nat.Prime p ∧ Nat.Prime r ∧ z + 1 ≤ p ∧ p ≤ r ∧ u = p * r ∧ u.minFac = p := by
  have hr : z + 1 ≤ u.minFac := Nat.succ_le_of_lt hrough
  rcases LimitsAndBounds.PrimeGaps.MaxNextPrimeGap.post_cube_root_omega_ge_three_empty
      hu2 hr (huE.trans_lt hcube) with hone | htwo
  · exact False.elim (hcomp (bigOmega_eq_one_imp_prime hu2 hone))
  obtain ⟨p, r, hp, hpr, hle, hprod⟩ := (bigOmega_two_factor_unique hu2).mp htwo
  have hmin : u.minFac = p := by
    rw [hprod]
    exact (minFac_and_gpfOf_semiprime hp hpr hle).1
  rw [hmin] at hr
  exact ⟨p, r, hp, hpr, hr, hle, hprod, hmin⟩

/-- Uniqueness of the offset-timed owner `d` (`d^2 ≤ u`) for any cubic-rough composite `u`. -/
theorem unique_offsetTimed_owner_of_subcubic {E z u d : ℕ}
    (hu2 : 2 ≤ u) (hrough : z < u.minFac) (huE : u ≤ E) (hcube : E < (z + 1) ^ 3)
    (hd : Nat.Prime d) (hdvd : d ∣ u) (hsq : d ^ 2 ≤ u) :
    ¬ Nat.Prime u ∧ d = u.minFac := by
  have hcomp : ¬ Nat.Prime u := by
    intro hpr
    have hdeq : d = u := (Nat.prime_dvd_prime_iff_eq hd hpr).mp hdvd
    subst hdeq
    nlinarith [hd.two_le]
  obtain ⟨p, r, hp, hr, _, hpr, hprod, hmin⟩ :=
    subcubic_semiprime_factorization hu2 hrough huE hcube hcomp
  have hdivpr : d ∣ p * r := hprod ▸ hdvd
  rcases hd.dvd_mul.mp hdivpr with hdp | hdr
  · have hdeq : d = p := (Nat.prime_dvd_prime_iff_eq hd hp).mp hdp
    exact ⟨hcomp, by rw [hdeq, hmin]⟩
  · have hdeq : d = r := (Nat.prime_dvd_prime_iff_eq hd hr).mp hdr
    have hrr : r * r ≤ p * r := by
      have : r ^ 2 ≤ p * r := by simpa only [hdeq, hprod] using hsq
      simpa only [sq] using this
    have hrp : r ≤ p := Nat.le_of_mul_le_mul_right hrr hr.pos
    have hpeqr : p = r := le_antisymm hpr hrp
    exact ⟨hcomp, by rw [hdeq, ← hpeqr, hmin]⟩

/-- **Pseudoprime Offset-Timing Zero-Slack Identity (Upper Carrier Form):**
    On any cubic-rough finite set `U_clear ⊆ [2, E]` with `E < (z + 1)^3`,
    enforcing the square-offset birth horizon `d^2 ≤ u` makes the Hard Middle fibers
    pairwise disjoint and yields an exact zero-slack conservation law:
      `|U_clear.filter Prime| + ∑ d ∈ (z, sqrt(E)], |{u ∈ U_clear : d ∣ u ∧ d^2 ≤ u}| = |U_clear|`. -/
theorem offset_timing_zero_slack_identity {E z : ℕ} (U_clear : Finset ℕ)
    (hcube : E < (z + 1) ^ 3)
    (hU : ∀ u ∈ U_clear, 2 ≤ u ∧ u ≤ E ∧ z < u.minFac) :
    (U_clear.filter Nat.Prime).card +
      ∑ d ∈ hardMiddlePrimes E z, (offsetTimedFiber U_clear d).card = U_clear.card := by
  let S := hardMiddlePrimes E z
  have hdisj : (S : Set ℕ).PairwiseDisjoint (offsetTimedFiber U_clear) := by
    intro d₁ hd₁ d₂ hd₂ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro u hu₁ hu₂
    have hp₁ : Nat.Prime d₁ := (Finset.mem_filter.mp (Finset.mem_coe.mp hd₁)).2
    have hp₂ : Nat.Prime d₂ := (Finset.mem_filter.mp (Finset.mem_coe.mp hd₂)).2
    obtain ⟨huU, hdvd₁, hsq₁⟩ := Finset.mem_filter.mp hu₁
    obtain ⟨_, hdvd₂, hsq₂⟩ := Finset.mem_filter.mp hu₂
    obtain ⟨hu2, huE, hrough⟩ := hU u huU
    have heq₁ := (unique_offsetTimed_owner_of_subcubic hu2 hrough huE hcube hp₁ hdvd₁ hsq₁).2
    have heq₂ := (unique_offsetTimed_owner_of_subcubic hu2 hrough huE hcube hp₂ hdvd₂ hsq₂).2
    exact hne (heq₁.trans heq₂.symm)
  have hbi_eq : S.biUnion (offsetTimedFiber U_clear) = U_clear.filter (fun u => ¬ Nat.Prime u) := by
    ext u
    rw [Finset.mem_biUnion, Finset.mem_filter]
    constructor
    · rintro ⟨d, hdS, huF⟩
      have hpd : Nat.Prime d := (Finset.mem_filter.mp hdS).2
      obtain ⟨huU, hdvd, hsq⟩ := Finset.mem_filter.mp huF
      obtain ⟨hu2, huE, hrough⟩ := hU u huU
      exact ⟨huU, (unique_offsetTimed_owner_of_subcubic hu2 hrough huE hcube hpd hdvd hsq).1⟩
    · rintro ⟨huU, hcomp⟩
      obtain ⟨hu2, huE, hrough⟩ := hU u huU
      obtain ⟨p, r, hp, _, hzp, hpr, hprod, _⟩ :=
        subcubic_semiprime_factorization hu2 hrough huE hcube hcomp
      have hpsq : p ^ 2 ≤ u := by
        rw [sq, hprod]
        exact Nat.mul_le_mul_left p hpr
      have hpE : p ≤ E.sqrt := Nat.le_sqrt.mpr (by simpa only [sq] using hpsq.trans huE)
      refine ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hzp, hpE⟩, hp⟩,
        Finset.mem_filter.mpr ⟨huU, ?_, hpsq⟩⟩
      rw [hprod]
      exact dvd_mul_right p r
  have hsum : ∑ d ∈ S, (offsetTimedFiber U_clear d).card =
      (U_clear.filter (fun u => ¬ Nat.Prime u)).card := by
    rw [← Finset.card_biUnion hdisj, hbi_eq]
  rw [hsum]
  exact card_filter_add_card_filter_not U_clear Nat.Prime

/-! ## 5. Lower-Prime-Indexed Offset Timing & Conditional Binary Goldbach Capstone -/

/-- Offset-timed fiber indexed directly on lower-prime sources `p ∈ P_clear` with mirror `E - p`. -/
def offsetTimedLowerFiber (E : ℕ) (P_clear : Finset ℕ) (d : ℕ) : Finset ℕ :=
  P_clear.filter (fun p => d ∣ (E - p) ∧ d ^ 2 ≤ E - p)

/-- Zero-slack offset-timing conservation directly on lower-prime sources `P_clear`. -/
theorem offset_timing_lower_zero_slack_identity {E z : ℕ} (P_clear : Finset ℕ)
    (hcube : E < (z + 1) ^ 3)
    (hP : ∀ p ∈ P_clear, 2 ≤ E - p ∧ E - p ≤ E ∧ z < (E - p).minFac) :
    (P_clear.filter (fun p => Nat.Prime (E - p))).card +
      ∑ d ∈ hardMiddlePrimes E z, (offsetTimedLowerFiber E P_clear d).card = P_clear.card := by
  let S := hardMiddlePrimes E z
  have hdisj : (S : Set ℕ).PairwiseDisjoint (offsetTimedLowerFiber E P_clear) := by
    intro d₁ hd₁ d₂ hd₂ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro p hp₁ hp₂
    have hpd₁ : Nat.Prime d₁ := (Finset.mem_filter.mp (Finset.mem_coe.mp hd₁)).2
    have hpd₂ : Nat.Prime d₂ := (Finset.mem_filter.mp (Finset.mem_coe.mp hd₂)).2
    obtain ⟨hpP, hdvd₁, hsq₁⟩ := Finset.mem_filter.mp hp₁
    obtain ⟨_, hdvd₂, hsq₂⟩ := Finset.mem_filter.mp hp₂
    obtain ⟨hu2, huE, hrough⟩ := hP p hpP
    have heq₁ := (unique_offsetTimed_owner_of_subcubic hu2 hrough huE hcube hpd₁ hdvd₁ hsq₁).2
    have heq₂ := (unique_offsetTimed_owner_of_subcubic hu2 hrough huE hcube hpd₂ hdvd₂ hsq₂).2
    exact hne (heq₁.trans heq₂.symm)
  have hbi_eq : S.biUnion (offsetTimedLowerFiber E P_clear) =
      P_clear.filter (fun p => ¬ Nat.Prime (E - p)) := by
    ext p
    rw [Finset.mem_biUnion, Finset.mem_filter]
    constructor
    · rintro ⟨d, hdS, hpF⟩
      have hpd : Nat.Prime d := (Finset.mem_filter.mp hdS).2
      obtain ⟨hpP, hdvd, hsq⟩ := Finset.mem_filter.mp hpF
      obtain ⟨hu2, huE, hrough⟩ := hP p hpP
      exact ⟨hpP, (unique_offsetTimed_owner_of_subcubic hu2 hrough huE hcube hpd hdvd hsq).1⟩
    · rintro ⟨hpP, hcomp⟩
      obtain ⟨hu2, huE, hrough⟩ := hP p hpP
      obtain ⟨q, r, hq, _, hzq, hqr, hprod, _⟩ :=
        subcubic_semiprime_factorization hu2 hrough huE hcube hcomp
      have hqsq : q ^ 2 ≤ E - p := by
        rw [sq, hprod]
        exact Nat.mul_le_mul_left q hqr
      have hqE : q ≤ E.sqrt := Nat.le_sqrt.mpr (by simpa only [sq] using hqsq.trans huE)
      refine ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hzq, hqE⟩, hq⟩,
        Finset.mem_filter.mpr ⟨hpP, ?_, hqsq⟩⟩
      rw [hprod]
      exact dvd_mul_right q r
  have hsum : ∑ d ∈ S, (offsetTimedLowerFiber E P_clear d).card =
      (P_clear.filter (fun p => ¬ Nat.Prime (E - p))).card := by
    rw [← Finset.card_biUnion hdisj, hbi_eq]
  rw [hsum]
  exact card_filter_add_card_filter_not P_clear (fun p => Nat.Prime (E - p))

/-- A prime dividing the target can strike at most its own lower-prime source. -/
theorem offsetTimedLowerFiber_subset_singleton_of_dvd_target {E d : ℕ} (P : Finset ℕ)
    (hd : Nat.Prime d) (hdE : d ∣ E) (hP : ∀ p ∈ P, Nat.Prime p ∧ p ≤ E) :
    offsetTimedLowerFiber E P d ⊆ {d} := by
  intro p hmem
  obtain ⟨hpP, hdm, _⟩ := Finset.mem_filter.mp hmem
  obtain ⟨hp, hpE⟩ := hP p hpP
  have hsum : d ∣ (E - p) + p := (Nat.sub_add_cancel hpE).symm ▸ hdE
  have hdp : d ∣ p := (Nat.dvd_add_right hdm).mp hsum
  exact Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hd hp).mp hdp).symm

/-- Candidate prime cofactors in the clipped source interval. The predicate can be
a cheap necessary test on lower sources, such as membership in specified residue classes. -/
def candidateCofactors (E L B d : ℕ) (T : ℕ → Prop) [DecidablePred T] : Finset ℕ :=
  (Finset.Icc d ((E - L) / d)).filter (fun k => Nat.Prime k ∧ E - B ≤ d*k ∧ T (E-d*k))

/-- An ownerwise upper bound using only prime cofactors and a necessary lower-source test.
The candidates can be counted without deciding primality of their reflected lower coordinates. -/
theorem card_offsetTimedLowerFiber_le_cofactors {E z L B d : ℕ} (P : Finset ℕ)
    (T : ℕ → Prop) [DecidablePred T] (hd : Nat.Prime d) (hBE : B ≤ E)
    (hcube : E < (z+1)^3)
    (hP : ∀ p ∈ P, L ≤ p ∧ p ≤ B ∧ T p ∧ 2 ≤ E-p ∧ z < (E-p).minFac) :
    (offsetTimedLowerFiber E P d).card ≤ (candidateCofactors E L B d T).card := by
  have hit {p : ℕ} (hm : p ∈ offsetTimedLowerFiber E P d) :
      ∃ k : ℕ, k ∈ candidateCofactors E L B d T ∧ E-p = d*k := by
    obtain ⟨hp, hdv, hs⟩ := Finset.mem_filter.mp hm
    obtain ⟨hL, hB, ht, h₂, hz⟩ := hP p hp
    obtain ⟨hc, he⟩ := unique_offsetTimed_owner_of_subcubic h₂ hz (Nat.sub_le E p) hcube hd hdv hs
    obtain ⟨a,k,_,hk,_,hak,hprod,hmin⟩ :=
      subcubic_semiprime_factorization h₂ hz (Nat.sub_le E p) hcube hc
    obtain rfl : d = a := he.trans hmin
    have hback : E-d*k = p := by rw [← hprod, Nat.sub_sub_self (hB.trans hBE)]
    refine ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hak, ?_⟩, hk, ?_, hback ▸ ht⟩, hprod⟩
    · apply (Nat.le_div_iff_mul_le hd.pos).mpr
      rw [Nat.mul_comm k d, ← hprod]
      exact Nat.sub_le_sub_left hL E
    · rw [← hprod]
      exact Nat.sub_le_sub_left hB E
  have hsub : offsetTimedLowerFiber E P d ⊆
      (candidateCofactors E L B d T).image (fun k => E-d*k) := by
    intro p hm
    obtain ⟨k, hk, hprod⟩ := hit hm
    refine Finset.mem_image.mpr ⟨k, hk, ?_⟩
    rw [← hprod, Nat.sub_sub_self ((hP p (Finset.mem_filter.mp hm).1).2.1.trans hBE)]
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

/-- A lower bound for prime mirrors after subtracting candidate cofactor counts.
For a carrier of lower primes each survivor gives a pair at this same target. -/
theorem primeMirrorCount_ge_cofactor_floor {E z L B : ℕ} (P : Finset ℕ)
    (T : ℕ → Prop) [DecidablePred T] (hBE : B ≤ E) (hcube : E < (z+1)^3)
    (hP : ∀ p ∈ P, L ≤ p ∧ p ≤ B ∧ T p ∧ 2 ≤ E-p ∧ z < (E-p).minFac) :
    P.card - (∑ d ∈ hardMiddlePrimes E z, (candidateCofactors E L B d T).card) ≤
      (P.filter (fun p => Nat.Prime (E-p))).card := by
  have hcount := offset_timing_lower_zero_slack_identity P hcube (fun p hp =>
    ⟨(hP p hp).2.2.2.1, Nat.sub_le _ _, (hP p hp).2.2.2.2⟩)
  have hcap : (∑ d ∈ hardMiddlePrimes E z, (offsetTimedLowerFiber E P d).card) ≤
      ∑ d ∈ hardMiddlePrimes E z, (candidateCofactors E L B d T).card :=
    Finset.sum_le_sum (fun d hd => card_offsetTimedLowerFiber_le_cofactors P T
      (Finset.mem_filter.mp hd).2 hBE hcube hP)
  exact Nat.sub_le_of_le_add (by linarith)

/-- Any strict offset-timed margin `S1_offset < |P_clear|` produces a Goldbach prime pair. -/
theorem goldbachPrimePair_of_offsetTiming_margin {M z : ℕ} (P_clear : Finset ℕ)
    (hcube : 2 * M < (z + 1) ^ 3)
    (hP : ∀ p ∈ P_clear, Nat.Prime p ∧ p ≤ M ∧ z < (2 * M - p).minFac)
    (hmargin : ∑ d ∈ hardMiddlePrimes (2 * M) z, (offsetTimedLowerFiber (2 * M) P_clear d).card <
      P_clear.card) :
    Nonempty (GoldbachPrimePair (2 * M)) := by
  have hP_mirror : ∀ p ∈ P_clear, 2 ≤ 2 * M - p ∧ 2 * M - p ≤ 2 * M ∧ z < (2 * M - p).minFac := by
    intro p hp
    obtain ⟨hpr, hpM, hrough⟩ := hP p hp
    have hp2 : 2 ≤ p := hpr.two_le
    exact ⟨Nat.le_sub_of_add_le (by linarith), Nat.sub_le _ _, hrough⟩
  have hid := offset_timing_lower_zero_slack_identity (E := 2 * M) P_clear hcube hP_mirror
  obtain ⟨p, hp⟩ := Finset.card_pos.mp
    (show 0 < (P_clear.filter (fun p => Nat.Prime (2 * M - p))).card by linarith)
  obtain ⟨hpP, hqPrime⟩ := Finset.mem_filter.mp hp
  obtain ⟨hpPrime, hpM, _⟩ := hP p hpP
  have hsum : p + (2 * M - p) = 2 * M := Nat.add_sub_of_le (by linarith)
  exact ⟨⟨p, 2 * M - p, hpPrime, hqPrime, Nat.le_sub_of_add_le (by linarith), hsum⟩⟩

/-- Conditional Route 4B offset-timing premise above a constructive prefix `M_prefix`. -/
def OffsetTimingMarginAbove (M_prefix : ℕ) : Prop :=
  ∀ M : ℕ, M_prefix < M → ResidualMidpoint M →
    ∃ z : ℕ, ∃ P_clear : Finset ℕ,
      2 * M < (z + 1) ^ 3 ∧
      (∀ p ∈ P_clear, Nat.Prime p ∧ p ≤ M ∧ z < (2 * M - p).minFac) ∧
      ∑ d ∈ hardMiddlePrimes (2 * M) z, (offsetTimedLowerFiber (2 * M) P_clear d).card <
        P_clear.card

/-- Conditional Binary Goldbach capstone wired directly to Stage 08's constructive `M ≤ 30,030` base. -/
theorem binary_goldbach_of_offsetTiming_margin_above_30030
    (h : OffsetTimingMarginAbove 30030) :
    ∀ E : ℕ, 4 ≤ E → E % 2 = 0 → Nonempty (GoldbachPrimePair E) :=
  ExactFlickerGeneralizedGoldbachBinary.binary_goldbach_from_constructive_base_and_wave_activation
    (fun M hM hres => by
      obtain ⟨z, P_clear, hcube, hP, hmargin⟩ := h M hM hres
      exact (WaveActivation.midpointWaveActivation_iff_goldbachPrimePair
        (by linarith [hres.1])).mpr (goldbachPrimePair_of_offsetTiming_margin P_clear hcube hP hmargin))

/-- With a freely chosen carrier, a known pair supplies a singleton with positive margin.
The converse direction identifies precisely the pointwise content of the global premise. -/
theorem offsetTimingMarginAbove_30030_iff_binary_goldbach :
    OffsetTimingMarginAbove 30030 ↔
      ∀ E : ℕ, 4 ≤ E → E % 2 = 0 → Nonempty (GoldbachPrimePair E) := by
  refine ⟨binary_goldbach_of_offsetTiming_margin_above_30030, ?_⟩
  intro h M hM _
  obtain ⟨⟨p, q, hp, hq, hord, hsum⟩⟩ := h (2 * M) (by linarith) (by simp)
  change Nat.Prime p at hp
  change Nat.Prime q at hq
  have hmirror : 2 * M - p = q := by rw [← hsum, Nat.add_sub_cancel_left]
  have hq2 := hq.two_le
  have hpred : q - 1 + 1 = q := Nat.sub_add_cancel hq.pos
  have hcube : 2 * M < (q - 1 + 1) ^ 3 := by
    rw [hpred]
    have hs := Nat.mul_le_mul_right q hq2
    have ht := Nat.mul_le_mul_right (q * q) hq2
    nlinarith
  refine ⟨q - 1, {p}, hcube, ?_, ?_⟩
  · intro a ha
    obtain rfl := Finset.mem_singleton.mp ha
    exact ⟨hp, by linarith, by rw [hmirror, hq.minFac_eq]; exact Nat.sub_lt hq.pos Nat.one_pos⟩
  · have hid := offset_timing_lower_zero_slack_identity (E := 2 * M) {p} hcube (by
      intro a ha
      obtain rfl := Finset.mem_singleton.mp ha
      exact ⟨hmirror ▸ hq2, Nat.sub_le _ _, by rw [hmirror, hq.minFac_eq]; exact Nat.sub_lt hq.pos Nat.one_pos⟩)
    have hhit : p ∈ ({p} : Finset ℕ).filter (fun a => Nat.Prime (2 * M - a)) :=
      Finset.mem_filter.mpr ⟨Finset.mem_singleton_self p, hmirror ▸ hq⟩
    exact Nat.lt_of_not_ge (fun hge => by
      have hpos := Finset.card_pos.mpr ⟨p, hhit⟩
      linarith)

/-! ## 6. Reciprocal Wave Segments (`H1–H4`) & Near-Square `H4` Double-Hit Localization -/

def bandH1 (E z c₁ : ℕ) : Finset ℕ :=
  (hardMiddlePrimes E z).filter (fun d => d ≤ c₁)

def bandH2 (E z c₁ c₂ : ℕ) : Finset ℕ :=
  (hardMiddlePrimes E z).filter (fun d => c₁ < d ∧ d ≤ c₂)

def bandH3 (E z c₂ : ℕ) : Finset ℕ :=
  (hardMiddlePrimes E z).filter (fun d => c₂ < d ∧ d ≤ (E / 2).sqrt)

def bandH4 (E z : ℕ) : Finset ℕ :=
  (hardMiddlePrimes E z).filter (fun d => (E / 2).sqrt < d)

/-- Exact `H1 + H2 + H3 + H4` conservation for any additive weight on the Hard Middle `(z, sqrt(E)]`. -/
theorem hardMiddle_H1_H4_conservation {E z c₁ c₂ : ℕ}
    (h12 : c₁ ≤ c₂) (h2R : c₂ ≤ (E / 2).sqrt) (f : ℕ → ℕ) :
    (∑ d ∈ bandH1 E z c₁, f d) + (∑ d ∈ bandH2 E z c₁ c₂, f d) +
    (∑ d ∈ bandH3 E z c₂, f d) + (∑ d ∈ bandH4 E z, f d) =
    ∑ d ∈ hardMiddlePrimes E z, f d := by
  let S := hardMiddlePrimes E z
  let R := (E / 2).sqrt
  have hsplitR := sum_filter_add_sum_filter_not_nat S (fun d => d ≤ R) f
  have hH4_eq : S.filter (fun d => ¬ d ≤ R) = bandH4 E z := by
    ext d; simp only [bandH4, Finset.mem_filter, not_le, S, R]
  have hsplit2 := sum_filter_add_sum_filter_not_nat (S.filter (fun d => d ≤ R)) (fun d => d ≤ c₂) f
  have hle2_eq : (S.filter (fun d => d ≤ R)).filter (fun d => d ≤ c₂) = S.filter (fun d => d ≤ c₂) := by
    ext d
    simp only [Finset.mem_filter]
    exact ⟨fun ⟨⟨hd, _⟩, hc2⟩ => ⟨hd, hc2⟩, fun ⟨hd, hc2⟩ => ⟨⟨hd, hc2.trans h2R⟩, hc2⟩⟩
  have hH3_eq : (S.filter (fun d => d ≤ R)).filter (fun d => ¬ d ≤ c₂) = bandH3 E z c₂ := by
    ext d
    simp only [bandH3, Finset.mem_filter, not_le, S, R]
    exact ⟨fun ⟨⟨hd, hdR⟩, hc2⟩ => ⟨hd, hc2, hdR⟩, fun ⟨hd, hc2, hdR⟩ => ⟨⟨hd, hdR⟩, hc2⟩⟩
  have hsplit1 := sum_filter_add_sum_filter_not_nat (S.filter (fun d => d ≤ c₂)) (fun d => d ≤ c₁) f
  have hH1_eq : (S.filter (fun d => d ≤ c₂)).filter (fun d => d ≤ c₁) = bandH1 E z c₁ := by
    ext d
    simp only [bandH1, Finset.mem_filter, S]
    exact ⟨fun ⟨⟨hd, _⟩, hc1⟩ => ⟨hd, hc1⟩, fun ⟨hd, hc1⟩ => ⟨⟨hd, hc1.trans h12⟩, hc1⟩⟩
  have hH2_eq : (S.filter (fun d => d ≤ c₂)).filter (fun d => ¬ d ≤ c₁) = bandH2 E z c₁ c₂ := by
    ext d
    simp only [bandH2, Finset.mem_filter, not_le, S]
    exact ⟨fun ⟨⟨hd, hc2⟩, hc1⟩ => ⟨hd, hc1, hc2⟩, fun ⟨hd, hc1, hc2⟩ => ⟨⟨hd, hc2⟩, hc1⟩⟩
  rw [hH4_eq] at hsplitR
  rw [hle2_eq, hH3_eq] at hsplit2
  rw [hH1_eq, hH2_eq] at hsplit1
  linarith

/-- **Near-Square `H4` Double-Hit Localization:**
    Every divisor hit `q ∈ hardMiddlePrimes E z` eliminated by Pseudoprime Offset Timing
    (`u < q^2`) on an upper mirror `u ≥ E / 2` satisfies `floor(sqrt(E/2)) < q`, i.e., `q ∈ bandH4`. -/
theorem double_hit_gpf_in_H4 {E z u q : ℕ} (hq : q ∈ hardMiddlePrimes E z)
    (hu_hi : E / 2 ≤ u) (hgt : u < q ^ 2) : q ∈ bandH4 E z := by
  refine Finset.mem_filter.mpr ⟨hq, ?_⟩
  by_contra hle
  have hqR : q ≤ (E / 2).sqrt := le_of_not_gt hle
  have hmul : q * q ≤ (E / 2).sqrt * (E / 2).sqrt := Nat.mul_le_mul hqR hqR
  have hsqle : q ^ 2 ≤ E / 2 := by
    rw [sq]
    exact hmul.trans (Nat.sqrt_le (E / 2))
  linarith

/-- Exact reconciliation of raw Hard-Middle hits vs. offset-timed hits + eliminated `H4` double-hits. -/
theorem raw_hits_eq_offset_plus_eliminated_H4 {E z : ℕ} (U_clear : Finset ℕ)
    (hhi : ∀ u ∈ U_clear, E / 2 ≤ u) :
    (∑ d ∈ hardMiddlePrimes E z, (rawDivisorFiber U_clear d).card) =
    (∑ d ∈ hardMiddlePrimes E z, (offsetTimedFiber U_clear d).card) +
    (∑ d ∈ bandH4 E z, (eliminatedGpfFiber U_clear d).card) := by
  let S := hardMiddlePrimes E z
  have hpt : ∀ d ∈ S,
      (rawDivisorFiber U_clear d).card =
      (offsetTimedFiber U_clear d).card + (eliminatedGpfFiber U_clear d).card := by
    intro d _
    have hsplit := card_filter_add_card_filter_not (rawDivisorFiber U_clear d) (fun u => d ^ 2 ≤ u)
    have hoff : (rawDivisorFiber U_clear d).filter (fun u => d ^ 2 ≤ u) = offsetTimedFiber U_clear d := by
      ext u; simp only [rawDivisorFiber, offsetTimedFiber, Finset.mem_filter, and_assoc]
    have helim : (rawDivisorFiber U_clear d).filter (fun u => ¬ d ^ 2 ≤ u) = eliminatedGpfFiber U_clear d := by
      ext u; simp only [rawDivisorFiber, eliminatedGpfFiber, Finset.mem_filter, not_le, and_assoc]
    rw [hoff, helim] at hsplit
    exact hsplit.symm
  have hsum_all : (∑ d ∈ S, (rawDivisorFiber U_clear d).card) =
      (∑ d ∈ S, (offsetTimedFiber U_clear d).card) + (∑ d ∈ S, (eliminatedGpfFiber U_clear d).card) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl hpt
  have hsplitH4 := sum_filter_add_sum_filter_not_nat S (fun d => (E / 2).sqrt < d)
    (fun d => (eliminatedGpfFiber U_clear d).card)
  have hzero : ∑ d ∈ S.filter (fun d => ¬ (E / 2).sqrt < d), (eliminatedGpfFiber U_clear d).card = 0 := by
    apply Finset.sum_eq_zero
    intro d hd
    obtain ⟨hdS, hdnot⟩ := Finset.mem_filter.mp hd
    apply Finset.card_eq_zero.mpr
    rw [Finset.eq_empty_iff_forall_notMem]
    intro u hu
    obtain ⟨huU, _, hlt⟩ := Finset.mem_filter.mp hu
    have hmem4 := double_hit_gpf_in_H4 hdS (hhi u huU) hlt
    exact hdnot (Finset.mem_filter.mp hmem4).2
  have hH4_sum : ∑ d ∈ S, (eliminatedGpfFiber U_clear d).card =
      ∑ d ∈ bandH4 E z, (eliminatedGpfFiber U_clear d).card := by
    rw [← hsplitH4, hzero, Nat.add_zero]
    rfl
  rw [hsum_all, hH4_sum]

/-! ## Executable finite checks -/

/-- Ceiling cube root using the certified integer root at the predecessor. -/
def ceilCbrtExec : ℕ → ℕ
  | 0 => 0
  | n + 1 => irootExec n 3 + 1

theorem ceilCbrtExec_le_iff (n k : ℕ) : ceilCbrtExec n ≤ k ↔ n ≤ k ^ 3 := by
  cases n with
  | zero => simp [ceilCbrtExec]
  | succ n =>
    change irootExec n 3 < k ↔ n < k ^ 3
    exact lt_iff_lt_of_le_iff_le (le_irootExec_iff (by norm_num : 1 ≤ 3))

/-- Eighth root of the cube, with integer rounding at the final root. -/
def floor38Exec (n : ℕ) : ℕ := irootExec (n ^ 3) 8

theorem le_floor38Exec_iff (n k : ℕ) : k ≤ floor38Exec n ↔ k ^ 8 ≤ n ^ 3 :=
  le_irootExec_iff (by norm_num)

/-- Construct an ordered pair from the project's verified primality checker. -/
theorem goldbachPrimePair_of_cert {E p : ℕ} (hle : 2 * p ≤ E)
    (hp : OtherLocalLawsAndLimits.isPrimeSqrtExec p = true)
    (hq : OtherLocalLawsAndLimits.isPrimeSqrtExec (E - p) = true) :
    Nonempty (GoldbachPrimePair E) :=
  ⟨⟨p, E - p, (OtherLocalLawsAndLimits.isPrimeSqrtExec_eq_true_iff_prime _).mp hp,
    (OtherLocalLawsAndLimits.isPrimeSqrtExec_eq_true_iff_prime _).mp hq,
    Nat.le_sub_of_add_le (by linarith), Nat.add_sub_of_le (by linarith)⟩⟩

structure OffsetTimingAuditRow where
  E : ℕ
  z : ℕ
  c1 : ℕ
  c2 : ℕ
  rootM : ℕ
  rootE : ℕ
  pStreamCnt : ℕ
  uClearCnt : ℕ
  s1Raw : ℕ
  elimH4 : ℕ
  s1Off : ℕ
  wCount : ℕ
  h1 : ℕ
  h2 : ℕ
  h3 : ℕ
  h4 : ℕ
  deriving DecidableEq, Repr

def auditScanLoop (E M z c1 c2 rootM rootE step : ℕ) (needCop3 : Bool)
    (p : ℕ) (acc : OffsetTimingAuditRow) : ℕ → OffsetTimingAuditRow
  | 0 => acc
  | steps + 1 =>
    if M < p then acc
    else
      let acc' :=
        if ((!needCop3) || (p % 3 != 0)) && OtherLocalLawsAndLimits.isPrimeSqrtExec p then
          let u := E - p
          let d := Topologies.Domains.PvenDomains.unitYV4 u
          let acc1 := { acc with pStreamCnt := acc.pStreamCnt + 1 }
          if z < d then
            let acc2 := { acc1 with uClearCnt := acc1.uClearCnt + 1 }
            if d == u then
              { acc2 with wCount := acc2.wCount + 1 }
            else
              let cof := u / d
              let isDbl := (cof != d) && (cof <= rootE)
              let rawInc := if isDbl then 2 else 1
              let elimInc := if isDbl then 1 else 0
              { acc2 with
                s1Off := acc2.s1Off + 1
                s1Raw := acc2.s1Raw + rawInc
                elimH4 := acc2.elimH4 + elimInc
                h1 := acc2.h1 + if d <= c1 then 1 else 0
                h2 := acc2.h2 + if (c1 < d) && (d <= c2) then 1 else 0
                h3 := acc2.h3 + if (c2 < d) && (d <= rootM) then 1 else 0
                h4 := acc2.h4 + if rootM < d then 1 else 0 }
          else acc1
        else acc
      auditScanLoop E M z c1 c2 rootM rootE step needCop3 (p + step) acc' steps

/-- Step 4B Part A full source stream for an even target. The first source is at least 7. -/
def auditOffsetTimingExec (E : ℕ) : OffsetTimingAuditRow :=
  let M := E / 2
  let z := ceilCbrtExec E
  let rootM := Topologies.Domains.NaturalNumbers.isqrtExec M
  let rootE := Topologies.Domains.NaturalNumbers.isqrtExec E
  let halfR := rootM / 2
  let c1 := max z (min halfR (floor38Exec E))
  let c2 := max c1 halfR
  let init : OffsetTimingAuditRow :=
    { E := E, z := z, c1 := c1, c2 := c2, rootM := rootM, rootE := rootE,
      pStreamCnt := 0, uClearCnt := 0, s1Raw := 0, elimH4 := 0,
      s1Off := 0, wCount := 0, h1 := 0, h2 := 0, h3 := 0, h4 := 0 }
  let delta := E % 6
  if delta == 0 then
    auditScanLoop E M z c1 c2 rootM rootE 2 true 7 init (M + 1)
  else if delta == 2 then
    auditScanLoop E M z c1 c2 rootM rootE 6 false 7 init (M / 6 + 1)
  else
    auditScanLoop E M z c1 c2 rootM rootE 6 false 11 init (M / 6 + 1)

/-! ### Finite fixtures -/

private def noOddDivTree (n lo : ℕ) : ℕ → Bool
  | 0 => n % lo != 0
  | d + 1 => noOddDivTree n lo d && noOddDivTree n (lo + 2 ^ (d + 1)) d

private theorem noOddDivTree_sound (n : ℕ) :
    ∀ d lo : ℕ, noOddDivTree n lo d = true → ∀ j : ℕ, j < 2 ^ d → ¬ (lo + 2 * j) ∣ n := by
  intro d
  induction d with
  | zero =>
    intro lo hok j hj
    have hj0 : j = 0 := Nat.lt_one_iff.mp hj
    subst hj0
    simp only [noOddDivTree, bne_iff_ne, ne_eq, Nat.mul_zero, Nat.add_zero] at hok ⊢
    exact fun hd => hok (Nat.dvd_iff_mod_eq_zero.mp hd)
  | succ d ih =>
    intro lo hok j hj
    simp only [noOddDivTree, Bool.and_eq_true] at hok
    by_cases hlt : j < 2 ^ d
    · exact ih lo hok.1 j hlt
    · have hge : 2 ^ d ≤ j := le_of_not_gt hlt
      have hsub := Nat.add_sub_of_le hge
      have hpow : 2 ^ (d + 1) = 2 * 2 ^ d := by ring
      have hj' : j - 2 ^ d < 2 ^ d := by linarith
      have hstep := ih (lo + 2 ^ (d + 1)) hok.2 (j - 2 ^ d) hj'
      have heq : lo + 2 ^ (d + 1) + 2 * (j - 2 ^ d) = lo + 2 * j := by linarith
      rwa [heq] at hstep

private theorem prime_of_noOddDivTree {n d : ℕ}
    (hn2 : 2 < n) (hnodd : n % 2 = 1) (hcov : n < (3 + 2 * 2 ^ d) ^ 2)
    (hok : noOddDivTree n 3 d = true) : Nat.Prime n := by
  by_contra hcomp
  have hp : Nat.Prime n.minFac := Nat.minFac_prime (by linarith)
  have hsq : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self (by linarith) hcomp
  have hlt : n.minFac < 3 + 2 * 2 ^ d := by
    by_contra hge
    have h1 : (3 + 2 * 2 ^ d) ^ 2 ≤ n.minFac ^ 2 := Nat.pow_le_pow_left (le_of_not_gt hge) 2
    linarith
  have hne2 : n.minFac ≠ 2 := by
    intro h2
    have := Nat.dvd_iff_mod_eq_zero.mp (h2 ▸ Nat.minFac_dvd n)
    linarith
  have hodd_f : n.minFac % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two hne2)
  have hge3 : 3 ≤ n.minFac := by
    rcases eq_or_lt_of_le hp.two_le with h2 | hgt
    · exact False.elim (hne2 h2.symm)
    · exact hgt
  set j := (n.minFac - 3) / 2
  have hj_eq : 3 + 2 * j = n.minFac := by
    have hdm : 2 * j + (n.minFac - 3) % 2 = n.minFac - 3 := Nat.div_add_mod (n.minFac - 3) 2
    have hsub : n.minFac - 3 + 3 = n.minFac := Nat.sub_add_cancel hge3
    have hmod0 : (n.minFac - 3) % 2 = 0 := by
      have hlt2 : (n.minFac - 3) % 2 < 2 := Nat.mod_lt _ (by norm_num)
      generalize hr : (n.minFac - 3) % 2 = r at hlt2
      interval_cases r
      · rfl
      · have h1 : (n.minFac - 3 + 3) % 2 = 0 := by rw [Nat.add_mod, hr]
        rw [hsub] at h1; linarith
    rw [hmod0, add_zero] at hdm
    linarith
  have hj_lt : j < 2 ^ d := by linarith
  exact noOddDivTree_sound n d 3 hok j hj_lt (hj_eq.symm ▸ Nat.minFac_dvd n)

private theorem eq_of_le_and_lt_succ_sqrt {n k : ℕ} (hlo : k * k ≤ n) (hhi : n < (k + 1) ^ 2) :
    Topologies.Domains.NaturalNumbers.isqrtExec n = k := by
  rw [Topologies.Domains.NaturalNumbers.isqrtExec_eq_sqrt]
  exact le_antisymm (Nat.le_of_lt_succ (Nat.sqrt_lt'.mpr hhi)) (Nat.le_sqrt.mpr hlo)

private theorem eq_ceilCbrtExec {n k : ℕ} (hlo : (k - 1) ^ 3 < n) (hhi : n ≤ k ^ 3) :
    ceilCbrtExec n = k := by
  apply le_antisymm
  · exact (ceilCbrtExec_le_iff n k).mpr hhi
  · by_contra hlt
    have := (ceilCbrtExec_le_iff n (k - 1)).mp (Nat.le_sub_one_of_lt (lt_of_not_ge hlt))
    linarith

private theorem eq_floor38Exec {n k : ℕ} (hlo : k ^ 8 ≤ n ^ 3) (hhi : n ^ 3 < (k + 1) ^ 8) :
    floor38Exec n = k := by
  apply le_antisymm
  · by_contra hgt
    have := (le_floor38Exec_iff n (k + 1)).mp (Nat.succ_le_of_lt (lt_of_not_ge hgt))
    linarith
  · exact (le_floor38Exec_iff n k).mpr hlo

private theorem auditScanLoop_step_le (E M z c1 c2 rootM rootE step : ℕ) (needCop3 : Bool)
    (p : ℕ) (acc : OffsetTimingAuditRow) (a b : ℕ) (hle : p + a * step ≤ M + step) :
    auditScanLoop E M z c1 c2 rootM rootE step needCop3 p acc (a + b) =
      auditScanLoop E M z c1 c2 rootM rootE step needCop3 (p + a * step)
        (auditScanLoop E M z c1 c2 rootM rootE step needCop3 p acc a) b := by
  induction a generalizing p acc with
  | zero => simp [auditScanLoop]
  | succ k ih =>
    have hnotgt : ¬ M < p := by
      have : step ≤ (k + 1) * step := by nlinarith
      linarith
    have hnext_le : (p + step) + k * step ≤ M + step := by linarith
    have hadd_eq : p + (k + 1) * step = (p + step) + k * step := by ring
    have hstep1 : k + 1 + b = (k + b) + 1 := by ring
    rw [hstep1, auditScanLoop]; simp only [hnotgt, ite_false]
    conv_rhs => rw [auditScanLoop]; simp only [hnotgt, ite_false]
    rw [hadd_eq]; exact ih (p + step) _ hnext_le

private theorem auditScanLoop_chunk {E M z c1 c2 rootM rootE step : ℕ} {needCop3 : Bool}
    {p p' a b : ℕ} {acc acc' out : OffsetTimingAuditRow}
    (hle : p + a * step ≤ M + step) (hp : p + a * step = p')
    (h1 : auditScanLoop E M z c1 c2 rootM rootE step needCop3 p acc a = acc')
    (h2 : auditScanLoop E M z c1 c2 rootM rootE step needCop3 p' acc' b = out) :
    auditScanLoop E M z c1 c2 rootM rootE step needCop3 p acc (a + b) = out := by
  rw [auditScanLoop_step_le E M z c1 c2 rootM rootE step needCop3 p acc a b hle, hp, h1, h2]

private theorem auditOffsetTimingExec_mod4 {E M z f rootM rootE c1 c2 steps : ℕ}
    (hM : E / 2 = M) (hz : ceilCbrtExec E = z) (hf : floor38Exec E = f)
    (hm : Topologies.Domains.NaturalNumbers.isqrtExec M = rootM)
    (he : Topologies.Domains.NaturalNumbers.isqrtExec E = rootE)
    (hc1 : max z (min (rootM / 2) f) = c1) (hc2 : max c1 (rootM / 2) = c2)
    (hmod0 : (E % 6 == 0) = false) (hmod2 : (E % 6 == 2) = false) (hsteps : M / 6 + 1 = steps) :
    auditOffsetTimingExec E =
      auditScanLoop E M z c1 c2 rootM rootE 6 false 11
        { E := E, z := z, c1 := c1, c2 := c2, rootM := rootM, rootE := rootE,
          pStreamCnt := 0, uClearCnt := 0, s1Raw := 0, elimH4 := 0,
          s1Off := 0, wCount := 0, h1 := 0, h2 := 0, h3 := 0, h4 := 0 } steps := by
  unfold auditOffsetTimingExec; dsimp only
  rw [hM, hz, hf, hm, he, hc1, hc2, hmod0, hmod2, hsteps]
  simp only [Bool.false_eq_true, ite_false]

/-- Root cutoffs at the largest clipped Step 4B anchor. -/
theorem poc_cutoffs_at_high_anchor :
    ceilCbrtExec 14841476269624 = 24575 ∧ floor38Exec 14841476269624 = 86956 ∧
    Topologies.Domains.NaturalNumbers.isqrtExec 7420738134812 = 2724103 ∧
    Topologies.Domains.NaturalNumbers.isqrtExec 14841476269624 = 3852463 :=
  ⟨eq_ceilCbrtExec (by norm_num) (by norm_num),
   eq_floor38Exec (by norm_num) (by norm_num),
   eq_of_le_and_lt_succ_sqrt (by norm_num) (by norm_num),
   eq_of_le_and_lt_succ_sqrt (by norm_num) (by norm_num)⟩

theorem poc_audit_E214 :
    auditOffsetTimingExec 214 =
      { E := 214, z := 6, c1 := 6, c2 := 6, rootM := 10, rootE := 14,
        pStreamCnt := 13, uClearCnt := 10, s1Raw := 4, elimH4 := 1,
        s1Off := 3, wCount := 7, h1 := 0, h2 := 0, h3 := 2, h4 := 1 } := rfl

theorem poc_audit_E1000 :
    auditOffsetTimingExec 1000 =
      { E := 1000, z := 10, c1 := 11, c2 := 11, rootM := 22, rootE := 31,
        pStreamCnt := 47, uClearCnt := 40, s1Raw := 15, elimH4 := 2,
        s1Off := 13, wCount := 27, h1 := 3, h2 := 0, h3 := 7, h4 := 3 } := by
  let row (p u sr eh so w a b c d : ℕ) : OffsetTimingAuditRow :=
    { E := 1000, z := 10, c1 := 11, c2 := 11, rootM := 22, rootE := 31,
      pStreamCnt := p, uClearCnt := u, s1Raw := sr, elimH4 := eh,
      s1Off := so, wCount := w, h1 := a, h2 := b, h3 := c, h4 := d }
  rw [auditOffsetTimingExec_mod4 (M := 500) (z := 10) (f := 13) (rootM := 22) (rootE := 31)
      (c1 := 11) (c2 := 11) (steps := 21 + (21 + (21 + 21)))
      (by norm_num) (eq_ceilCbrtExec (by norm_num) (by norm_num))
      (eq_floor38Exec (by norm_num) (by norm_num))
      (eq_of_le_and_lt_succ_sqrt (by norm_num) (by norm_num))
      (eq_of_le_and_lt_succ_sqrt (by norm_num) (by norm_num))
      rfl rfl rfl rfl (by norm_num)]
  refine auditScanLoop_chunk (acc' := row 15 13 5 1 4 9 1 0 1 2) (p' := 137) (by norm_num) (by norm_num) rfl ?_
  refine auditScanLoop_chunk (acc' := row 27 23 8 1 7 16 2 0 2 3) (p' := 263) (by norm_num) (by norm_num) rfl ?_
  refine auditScanLoop_chunk (acc' := row 37 32 11 1 10 22 3 0 4 3) (p' := 389) (by norm_num) (by norm_num) rfl ?_
  rfl

theorem poc_audit_E3004 :
    auditOffsetTimingExec 3004 =
      { E := 3004, z := 15, c1 := 19, c2 := 19, rootM := 38, rootE := 54,
        pStreamCnt := 121, uClearCnt := 64, s1Raw := 28, elimH4 := 3,
        s1Off := 25, wCount := 39, h1 := 8, h2 := 0, h3 := 11, h4 := 6 } := by
  let row (p u sr eh so w a b c d : ℕ) : OffsetTimingAuditRow :=
    { E := 3004, z := 15, c1 := 19, c2 := 19, rootM := 38, rootE := 54,
      pStreamCnt := p, uClearCnt := u, s1Raw := sr, elimH4 := eh,
      s1Off := so, wCount := w, h1 := a, h2 := b, h3 := c, h4 := d }
  rw [auditOffsetTimingExec_mod4 (M := 1502) (z := 15) (f := 20) (rootM := 38) (rootE := 54)
      (c1 := 19) (c2 := 19)
      (steps := 25 + (25 + (25 + (25 + (25 + (25 + (25 + (25 + (25 + 26)))))))))
      (by norm_num) (eq_ceilCbrtExec (by norm_num) (by norm_num))
      (eq_floor38Exec (by norm_num) (by norm_num))
      (eq_of_le_and_lt_succ_sqrt (by norm_num) (by norm_num))
      (eq_of_le_and_lt_succ_sqrt (by norm_num) (by norm_num))
      rfl rfl rfl rfl (by norm_num)]
  refine auditScanLoop_chunk (acc' := row 17 8 4 0 4 4 0 0 2 2) (p' := 161) (by norm_num) (by norm_num) rfl ?_
  refine auditScanLoop_chunk (acc' := row 31 17 8 0 8 9 2 0 3 3) (p' := 311) (by norm_num) (by norm_num) rfl ?_
  refine auditScanLoop_chunk (acc' := row 43 23 10 0 10 13 3 0 4 3) (p' := 461) (by norm_num) (by norm_num) rfl ?_
  refine auditScanLoop_chunk (acc' := row 56 30 12 0 12 18 3 0 4 5) (p' := 611) (by norm_num) (by norm_num) rfl ?_
  refine auditScanLoop_chunk (acc' := row 66 33 13 0 13 20 4 0 4 5) (p' := 761) (by norm_num) (by norm_num) rfl ?_
  refine auditScanLoop_chunk (acc' := row 77 40 17 0 17 23 5 0 7 5) (p' := 911) (by norm_num) (by norm_num) rfl ?_
  refine auditScanLoop_chunk (acc' := row 89 45 20 1 19 26 6 0 7 6) (p' := 1061) (by norm_num) (by norm_num) rfl ?_
  refine auditScanLoop_chunk (acc' := row 99 53 23 1 22 31 7 0 9 6) (p' := 1211) (by norm_num) (by norm_num) rfl ?_
  refine auditScanLoop_chunk (acc' := row 109 56 23 1 22 34 7 0 9 6) (p' := 1361) (by norm_num) (by norm_num) rfl ?_
  rfl

/-- Constructive certified Goldbach pair at the primorial anchor `E = 60,064 = 2*P_6# + 4`
    (`47 + 60017 = 60,064`, both `> z = 40`). -/
theorem poc_goldbach_60064_certified : Nonempty (GoldbachPrimePair 60064) :=
  ⟨⟨47, 60017,
    prime_of_noOddDivTree (d := 2) (by norm_num) (by norm_num) (by norm_num) rfl,
    prime_of_noOddDivTree (d := 7) (by norm_num) (by norm_num) (by norm_num) rfl,
    by norm_num, by norm_num⟩⟩

/-- Constructive certified Goldbach pair at the sampled `2^21` octave minimum `E = 2,090,584`
    (`227 + 2090357 = 2,090,584`, both `> z = 128`). -/
theorem poc_goldbach_2090584_certified : Nonempty (GoldbachPrimePair 2090584) :=
  ⟨⟨227, 2090357,
    prime_of_noOddDivTree (d := 3) (by norm_num) (by norm_num) (by norm_num) rfl,
    prime_of_noOddDivTree (d := 10) (by norm_num) (by norm_num) (by norm_num) rfl,
    by norm_num, by norm_num⟩⟩

end
end ExactFlickerTheorem.Goldbach.Research.OffsetTimingReciprocalWave
