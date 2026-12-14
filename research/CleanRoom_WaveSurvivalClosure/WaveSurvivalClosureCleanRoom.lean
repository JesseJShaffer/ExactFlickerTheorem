module

public import LimitsAndBounds.PrimeGaps.QuadraticStripCapacitatedCutAndWaveHandoffCore
public import Mathlib.Data.Nat.Totient
public import Mathlib.Tactic.NormNum.Prime

set_option autoImplicit false

/-!
# Clean Room Phase 2: All-Scale Wave-Survival Ladder and the Isolated Legendre Inequality

Strictly isolated research module (outside every `lakefile.toml` library root). Pure `ℕ`.
Every theorem below is universally quantified over symbolic `A, δ, j, Γ, p, N : ℕ`;
there is no finite cutoff anywhere in the mathematical content.

Builds on Phase 1 (`research/CleanRoom_FirstWaveObstruction`), which handled `J₁`, `J₂` and the
single unit-slot square-onset bound `p * p < (J₁ + 1) * A + δ`.

## Ladder proved here (all symbolic)
* Tier 1 / Tier 3 (`wsc_dead_run_covering`): `Γ` consecutive dead waves force the full
  `Γ * φ(A)` coprime-slot covering inequality by square-onset primes in `[p, √X]`.
* Tier 1 / Tier 3 explicit (`wsc_dead_run_explicit`): `Γ φ(A) ≤ (√X + 1 - p) * ((Γ A - 1) / p + 1)`.
* Tier 3 lanes (`wsc_dead_run_lanes`): for `Γ ≤ p`, aligned unit lanes carry `Γ` pairwise
  distinct owners, so `(p + Γ - 1)^2 < (j + Γ) * A + δ`.
* Tier 2 (`wsc_rough_partition`): exact coupled first-ownership partition of a square shell.
* Tier 4 (`wsc_cube_collapse`): above the cube cut every rough composite is `q * u`, `u` prime.
* Barrier (`wsc_uncoupled_cap_barrier`): for every `N ≥ 1` the uncoupled caps of `2, 3, 5` alone
  already reach the shell size `2N`, so no uncoupled additive cap sum can certify a shell.

## Isolated remaining inequality (Outcome B)
`CubeRoughSemiprimeDeficit N`: in the open shell `(N², (N+1)²)`, the cube-cut rough composites
are strictly fewer than the cube-cut rough numbers. `wsc_legendre_all_of_deficit` turns it
(for all `N ≥ 2`) into Legendre for all `N ≥ 1`, and `wsc_deficit_iff_legendre` shows that, for
each fixed `N`, nothing weaker can suffice. `wsc_legendre_all_of_wave_schedule` is the
equivalent native route through `#172.wave_to_wave_handoff_legendre`.
-/

namespace ExactFlickerTheorem.Research.CleanRoom.WaveSurvivalClosure

@[expose] public section

open ExactFlickerTheorem.LimitsAndBounds.PrimeGaps.QuadraticStripCapacitatedCutAndWaveHandoffCore

/-! ## Section 1: Horizon and window primitives -/

/-- Square-onset horizon: `p` is prime and every prime below `p` divides `A`. -/
def SquareOnsetHorizon (A p : ℕ) : Prop := Nat.Prime p ∧ ∀ r, Nat.Prime r → r < p → r ∣ A

/-- **Exact identity:** a prime factor of an address coprime to `A` lies at or above the horizon. -/
theorem wsc_prime_factor_ge_horizon {A p x m : ℕ} (hp : SquareOnsetHorizon A p)
    (hcop : Nat.Coprime A x) (hm : Nat.Prime m) (hmx : m ∣ x) : p ≤ m := by
  by_contra hlt
  have hAm : Nat.Coprime A m := Nat.Coprime.coprime_dvd_right hmx hcop
  exact hm.one_lt.ne' (Nat.Coprime.eq_one_of_dvd hAm.symm (hp.2 m hm (not_le.mp hlt)))

/-- **Exact identity:** a composite `x ≥ 2` has least prime factor `m` with `m * m ≤ x`. -/
theorem wsc_minFac_sq_le {x : ℕ} (hx : 2 ≤ x) (hnp : ¬ Nat.Prime x) :
    Nat.Prime (Nat.minFac x) ∧ Nat.minFac x * Nat.minFac x ≤ x := by
  refine ⟨Nat.minFac_prime (lt_of_lt_of_le one_lt_two hx).ne', ?_⟩
  have h := Nat.minFac_sq_le_self (by linarith) hnp
  rwa [sq] at h

/-- **Exact identity (window capacity):** a set of multiples of `q ≥ 1` inside a window of
length `L ≥ 1` has at most `(L - 1) / q + 1` elements. -/
theorem wsc_multiples_card_le {q s L : ℕ} (hq : 0 < q) (hL : 1 ≤ L) (S : Finset ℕ)
    (hS : ∀ x ∈ S, s ≤ x ∧ x < s + L ∧ q ∣ x) : S.card ≤ (L - 1) / q + 1 := by
  have hmaps : Set.MapsTo (fun x => (x - s) / q) (S : Set ℕ) (Finset.range ((L - 1) / q + 1)) := by
    intro x hx
    obtain ⟨h1, h2, _⟩ := hS x hx
    have hle : x - s ≤ L - 1 := by
      have := Nat.sub_add_cancel h1
      have := Nat.sub_add_cancel hL
      exact Nat.le_sub_of_add_le (by linarith)
    exact Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hle)))
  have hinj : Set.InjOn (fun x => (x - s) / q) (S : Set ℕ) := by
    intro x hx y hy hxy
    obtain ⟨hx1, _, hxq⟩ := hS x (Finset.mem_coe.mp hx)
    obtain ⟨hy1, _, hyq⟩ := hS y (Finset.mem_coe.mp hy)
    have key : ∀ a b : ℕ, s ≤ a → q ∣ a → q ∣ b → a < b → (a - s) / q < (b - s) / q := by
      intro a b ha hqa hqb hab
      have hd : q ∣ b - a := Nat.dvd_sub hqb hqa
      have hqd : q ≤ b - a := Nat.le_of_dvd (Nat.sub_pos_of_lt hab) hd
      have hb : a - s + q ≤ b - s := by
        have := Nat.sub_add_cancel ha
        have := Nat.sub_add_cancel (le_of_lt hab)
        have := Nat.sub_add_cancel (le_trans ha (le_of_lt hab))
        linarith
      have := Nat.div_le_div_right (c := q) hb
      rw [Nat.add_div_right _ hq] at this
      linarith
    rcases lt_trichotomy x y with h | h | h
    · exact absurd hxy (key x y hx1 hxq hyq h).ne
    · exact h
    · exact absurd hxy (key y x hy1 hyq hxq h).ne'
  have := Finset.card_le_card_of_injOn _ hmaps hinj
  rwa [Finset.card_range] at this

/-- **Exact identity:** a window `[s, s + Γ * A)` contains exactly `Γ * φ(A)` slots coprime to `A`
(every full wave carries exactly `φ(A)` coprime slots, for every phase). -/
theorem wsc_coprime_count_run (A s Γ : ℕ) :
    ((Finset.Ico s (s + Γ * A)).filter (fun x => Nat.Coprime A x)).card = Γ * Nat.totient A := by
  induction Γ with
  | zero => simp
  | succ n ih =>
    have e : s + (n + 1) * A = s + n * A + A := by ring
    rw [e, ← Finset.Ico_union_Ico_eq_Ico (Nat.le_add_right s (n * A)) (Nat.le_add_right _ A),
      Finset.filter_union, Finset.card_union_of_disjoint
        (Finset.disjoint_filter_filter (Finset.Ico_disjoint_Ico_consecutive _ _ _)), ih,
      Nat.filter_coprime_Ico_eq_totient]
    ring

/-- **Exact identity:** a point of the run `[j A + δ, (j + Γ) A + δ)` lies in wave `j + i`, `i < Γ`. -/
theorem wsc_run_mem {A δ j Γ x : ℕ} (hA : 0 < A) (h1 : j * A + δ ≤ x) (h2 : x < j * A + δ + Γ * A) :
    ∃ i, i < Γ ∧ x ∈ waveInterval A δ (j + i) := by
  set s := j * A + δ
  have hd1 : (x - s) / A * A ≤ x - s := Nat.div_mul_le_self _ _
  have hd2 : x - s < ((x - s) / A + 1) * A := (Nat.div_lt_iff_lt_mul hA).mp (Nat.lt_succ_self _)
  have hsub := Nat.sub_add_cancel h1
  refine ⟨(x - s) / A, (Nat.div_lt_iff_lt_mul hA).mpr (by linarith), ?_⟩
  rw [waveInterval, Finset.mem_Ico]
  have e1 : (j + (x - s) / A) * A + δ = s + (x - s) / A * A := by ring
  have e2 : (j + (x - s) / A + 1) * A + δ = s + ((x - s) / A + 1) * A := by ring
  rw [e1, e2]
  exact ⟨by linarith, by linarith⟩

/-! ## Section 2: Tier 1 / Tier 3 — full `φ(A)` covering obstruction for `Γ` consecutive waves -/

/-- **Exact identity (dead-interval covering law):** if every point of `[s, s + L)` (`s ≥ 2`) is
composite, every slot coprime to `A` is owned by its least prime factor `q ∈ [p, √(s + L - 1)]`, and
each owner covers at most `(L - 1) / q + 1` slots. -/
theorem wsc_dead_interval_covering {A p s L : ℕ} (hp : SquareOnsetHorizon A p) (h2 : 2 ≤ s)
    (hL : 1 ≤ L) (hdead : ∀ x ∈ Finset.Ico s (s + L), ¬ Nat.Prime x) :
    ((Finset.Ico s (s + L)).filter (fun x => Nat.Coprime A x)).card ≤
      ∑ q ∈ (Finset.Icc p (Nat.sqrt (s + L - 1))).filter Nat.Prime, ((L - 1) / q + 1) := by
  set T := (Finset.Ico s (s + L)).filter (fun x => Nat.Coprime A x)
  set Q := (Finset.Icc p (Nat.sqrt (s + L - 1))).filter Nat.Prime
  have hmaps : Set.MapsTo Nat.minFac (T : Set ℕ) (Q : Set ℕ) := by
    intro x hx
    obtain ⟨hxI, hcop⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hx)
    obtain ⟨hxlo, hxhi⟩ := Finset.mem_Ico.mp hxI
    obtain ⟨hmP, hmsq⟩ := wsc_minFac_sq_le (le_trans h2 hxlo) (hdead x hxI)
    have hxle : x ≤ s + L - 1 := Nat.le_sub_of_add_le (by linarith)
    exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
      ⟨wsc_prime_factor_ge_horizon hp hcop hmP (Nat.minFac_dvd x),
        Nat.le_sqrt.mpr (le_trans hmsq hxle)⟩, hmP⟩)
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_le_sum fun q hq => wsc_multiples_card_le (s := s)
    (Nat.Prime.pos (Finset.mem_filter.mp hq).2) hL _ fun x hx => ?_
  obtain ⟨hxT, hxq⟩ := Finset.mem_filter.mp hx
  obtain ⟨hxlo, hxhi⟩ := Finset.mem_Ico.mp (Finset.mem_filter.mp hxT).1
  exact ⟨hxlo, hxhi, hxq ▸ Nat.minFac_dvd x⟩

/-- **Exact identity (Tier 1 for `Γ = 1`, Tier 3 for general `Γ`):** if the `Γ ≥ 1` consecutive
waves `j, …, j + Γ - 1` are all dead and `j * A + δ ≥ 2`, then
`Γ * φ(A) ≤ ∑_{q prime ∈ [p, √((j + Γ) A + δ - 1)]} ((Γ A - 1) / q + 1)`. -/
theorem wsc_dead_run_covering {A δ j Γ p : ℕ} (hA : 0 < A) (hΓ : 1 ≤ Γ) (hp : SquareOnsetHorizon A p)
    (h2 : 2 ≤ j * A + δ) (hdead : ∀ i, i < Γ → waveIsDead A δ (j + i)) :
    Γ * Nat.totient A ≤
      ∑ q ∈ (Finset.Icc p (Nat.sqrt ((j + Γ) * A + δ - 1))).filter Nat.Prime, ((Γ * A - 1) / q + 1) := by
  have hL : 1 ≤ Γ * A := Nat.mul_pos hΓ hA
  have e : (j + Γ) * A + δ = j * A + δ + Γ * A := by ring
  rw [← wsc_coprime_count_run A (j * A + δ) Γ, e]
  refine wsc_dead_interval_covering hp h2 hL fun x hx => ?_
  obtain ⟨h1, h3⟩ := Finset.mem_Ico.mp hx
  obtain ⟨i, hi, hxi⟩ := wsc_run_mem hA h1 h3
  exact hdead i hi x hxi

/-- **Exact identity (explicit symbolic Tier 1 / Tier 3 bound):** with `M = √((j + Γ) A + δ - 1)`,
a dead `Γ`-run forces `Γ * φ(A) ≤ (M + 1 - p) * ((Γ A - 1) / p + 1)`. -/
theorem wsc_dead_run_explicit {A δ j Γ p : ℕ} (hA : 0 < A) (hΓ : 1 ≤ Γ) (hp : SquareOnsetHorizon A p)
    (h2 : 2 ≤ j * A + δ) (hdead : ∀ i, i < Γ → waveIsDead A δ (j + i)) :
    Γ * Nat.totient A ≤ (Nat.sqrt ((j + Γ) * A + δ - 1) + 1 - p) * ((Γ * A - 1) / p + 1) := by
  refine le_trans (wsc_dead_run_covering hA hΓ hp h2 hdead) ?_
  refine le_trans (Finset.sum_le_card_nsmul _ _ ((Γ * A - 1) / p + 1) fun q hq => ?_) ?_
  · have hpq : p ≤ q := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1
    exact Nat.add_le_add_right (Nat.div_le_div_left hpq hp.1.pos) 1
  · rw [smul_eq_mul]
    refine Nat.mul_le_mul_right _ (le_trans (Finset.card_filter_le _ _) ?_)
    rw [Nat.card_Icc]

/-- **Exact identity:** every wave above `2` with phase `δ < A` contains a unit slot `x ≡ 1 (mod A)`. -/
theorem wsc_exists_unit_slot {A δ j : ℕ} (hA : 2 ≤ A) (hδ : δ < A) (h2 : 2 ≤ j * A + δ) :
    ∃ x, x ∈ waveInterval A δ j ∧ 2 ≤ x ∧ Nat.Coprime A x := by
  have hup : (j + 1) * A + δ = j * A + δ + A := by ring
  rcases Nat.lt_or_ge δ 2 with hδ2 | hδ2
  · refine ⟨1 + j * A, ?_, by linarith, (Nat.coprime_add_mul_right_right A 1 j).mpr (Nat.coprime_one_right A)⟩
    rw [waveInterval, Finset.mem_Ico, hup]
    exact ⟨by linarith, by linarith⟩
  · refine ⟨1 + (j + 1) * A, ?_, by linarith,
      (Nat.coprime_add_mul_right_right A 1 (j + 1)).mpr (Nat.coprime_one_right A)⟩
    rw [waveInterval, Finset.mem_Ico, hup]
    exact ⟨by linarith, by linarith⟩

/-- **Exact identity (Tier 3 aligned-lane owners):** for `Γ ≤ p`, the aligned unit lanes
`x, x + A, …, x + (Γ - 1) A` of `Γ` consecutive dead waves have pairwise distinct least prime
factors in `[p, √((j + Γ) A + δ - 1)]`, hence `(p + Γ - 1)^2 < (j + Γ) * A + δ`. This generalizes
Phase 1's two-wave distinct-owner condition to `Γ` waves. -/
theorem wsc_dead_run_lanes {A δ j Γ p : ℕ} (hA : 2 ≤ A) (hδ : δ < A) (hΓ : 1 ≤ Γ) (hΓp : Γ ≤ p)
    (hp : SquareOnsetHorizon A p) (h2 : 2 ≤ j * A + δ) (hdead : ∀ i, i < Γ → waveIsDead A δ (j + i)) :
    (p + Γ - 1) * (p + Γ - 1) < (j + Γ) * A + δ := by
  obtain ⟨x, hx, hx2, hcop⟩ := wsc_exists_unit_slot hA hδ h2
  obtain ⟨hxlo, hxhi⟩ := Finset.mem_Ico.mp hx
  have hup : (j + 1) * A + δ = j * A + δ + A := by ring
  rw [hup] at hxhi
  set M := Nat.sqrt ((j + Γ) * A + δ - 1)
  have hX1 : 1 ≤ (j + Γ) * A + δ := le_trans (by norm_num) (le_trans h2 (Nat.add_le_add_right
    (Nat.mul_le_mul_right A (Nat.le_add_right j Γ)) δ))
  have lane_mem : ∀ i, i < Γ → x + i * A ∈ waveInterval A δ (j + i) := by
    intro i _
    rw [waveInterval, Finset.mem_Ico]
    have e1 : (j + i) * A + δ = j * A + δ + i * A := by ring
    have e2 : (j + i + 1) * A + δ = j * A + δ + A + i * A := by ring
    rw [e1, e2]
    exact ⟨by linarith, by linarith⟩
  have lane_owner : ∀ i, i < Γ → Nat.Prime (Nat.minFac (x + i * A)) ∧
      p ≤ Nat.minFac (x + i * A) ∧ Nat.minFac (x + i * A) ≤ M := by
    intro i hi
    have hxi2 : 2 ≤ x + i * A := le_trans hx2 (Nat.le_add_right _ _)
    obtain ⟨hmP, hmsq⟩ := wsc_minFac_sq_le hxi2 (hdead i hi _ (lane_mem i hi))
    have hcopi : Nat.Coprime A (x + i * A) := (Nat.coprime_add_mul_right_right A x i).mpr hcop
    have hxiX : x + i * A ≤ (j + Γ) * A + δ - 1 := by
      have hm := Finset.mem_Ico.mp (lane_mem i hi)
      have e3 : (j + i + 1) * A + δ ≤ (j + Γ) * A + δ :=
        Nat.add_le_add_right (Nat.mul_le_mul_right A (by linarith)) δ
      exact Nat.le_sub_of_add_le (by linarith [hm.2])
    exact ⟨hmP, wsc_prime_factor_ge_horizon hp hcopi hmP (Nat.minFac_dvd _),
      Nat.le_sqrt.mpr (le_trans hmsq hxiX)⟩
  have hinj : Set.InjOn (fun i => Nat.minFac (x + i * A)) (Finset.range Γ : Set ℕ) := by
    have key : ∀ a b, a < b → b < Γ → Nat.minFac (x + a * A) ≠ Nat.minFac (x + b * A) := by
      intro a b hab hb heq
      have ha : a < Γ := lt_trans hab hb
      obtain ⟨hmP, hmp, _⟩ := lane_owner a ha
      have hda : Nat.minFac (x + a * A) ∣ x + a * A := Nat.minFac_dvd _
      have hdb : Nat.minFac (x + a * A) ∣ x + b * A := heq ▸ Nat.minFac_dvd _
      have hdiff : Nat.minFac (x + a * A) ∣ (b - a) * A := by
        have e : x + b * A = x + a * A + (b - a) * A := by
          rw [Nat.sub_mul, add_assoc, Nat.add_sub_cancel' (Nat.mul_le_mul_right A (le_of_lt hab))]
        rw [e] at hdb
        exact (Nat.dvd_add_right hda).mp hdb
      rcases (Nat.Prime.dvd_mul hmP).mp hdiff with hd | hd
      · have := Nat.le_of_dvd (Nat.sub_pos_of_lt hab) hd
        have : b - a < Γ := lt_of_le_of_lt (Nat.sub_le b a) hb
        linarith
      · have hcopa : Nat.Coprime A (x + a * A) := (Nat.coprime_add_mul_right_right A x a).mpr hcop
        exact hmP.one_lt.ne' (Nat.Coprime.eq_one_of_dvd
          (Nat.Coprime.coprime_dvd_right hda hcopa).symm hd)
    intro a ha b hb hab
    rcases lt_trichotomy a b with h | h | h
    · exact absurd hab (key a b h (Finset.mem_range.mp hb))
    · exact h
    · exact absurd hab (key b a h (Finset.mem_range.mp ha)).symm
  have hmaps : Set.MapsTo (fun i => Nat.minFac (x + i * A)) (Finset.range Γ : Set ℕ)
      (Finset.Icc p M : Set ℕ) := fun i hi =>
    let h := lane_owner i (Finset.mem_range.mp hi)
    Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨h.2.1, h.2.2⟩)
  have hcard := Finset.card_le_card_of_injOn _ hmaps hinj
  rw [Finset.card_range, Nat.card_Icc] at hcard
  have hpM : p + Γ - 1 ≤ M := by
    have : Γ + p ≤ M + 1 := by
      have := Nat.sub_add_cancel (show p ≤ M + 1 by
        by_contra hcon
        have : M + 1 - p = 0 := Nat.sub_eq_zero_of_le (le_of_lt (not_le.mp hcon))
        linarith)
      linarith
    have := Nat.sub_add_cancel (show 1 ≤ p + Γ by linarith)
    linarith
  have hsq := Nat.sqrt_le' ((j + Γ) * A + δ - 1)
  have hsub := Nat.sub_add_cancel hX1
  have := Nat.mul_le_mul hpM hpM
  linarith

/-! ## Section 3: Tier 2 / Tier 4 — the open square shell, exact partition, cube collapse -/

/-- Open square shell `(N², (N+1)²)`. -/
def sqShell (N : ℕ) : Finset ℕ := Finset.Ioo (N ^ 2) ((N + 1) ^ 2)

/-- Primes in the shell. -/
def shellPrimeCount (N : ℕ) : ℕ := ((sqShell N).filter Nat.Prime).card

/-- `C`-rough numbers in the shell (least prime factor above `C`). -/
def roughCount (C N : ℕ) : ℕ := ((sqShell N).filter (fun x => C < Nat.minFac x)).card

/-- `C`-rough composites in the shell (cube-cut semiprimes once `(N+1)^2 ≤ (C+1)^3`). -/
def roughCompositeCount (C N : ℕ) : ℕ :=
  ((sqShell N).filter (fun x => C < Nat.minFac x ∧ ¬ Nat.Prime x)).card

/-- **Exact identity:** Legendre at `N` is exactly a prime in the shell. -/
theorem wsc_legendre_iff_shellPrime (N : ℕ) :
    (∃ p, Nat.Prime p ∧ N ^ 2 < p ∧ p < (N + 1) ^ 2) ↔ 0 < shellPrimeCount N := by
  constructor
  · rintro ⟨p, hp, h1, h2⟩
    exact Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨h1, h2⟩, hp⟩⟩
  · intro h
    obtain ⟨p, hpF⟩ := Finset.card_pos.mp h
    obtain ⟨hpI, hp⟩ := Finset.mem_filter.mp hpF
    obtain ⟨h1, h2⟩ := Finset.mem_Ioo.mp hpI
    exact ⟨p, hp, h1, h2⟩

/-- **Exact identity (shell as a single native wave):** the shell is the width-`2N`, phase
`N² + 1` wave `0`, so Legendre at `N` is exactly liveness of that wave. -/
theorem wsc_legendre_iff_shell_wave_live (N : ℕ) :
    (∃ p, Nat.Prime p ∧ N ^ 2 < p ∧ p < (N + 1) ^ 2) ↔ ¬ waveIsDead (2 * N) (N ^ 2 + 1) 0 := by
  have hsh : ∀ x, x ∈ waveInterval (2 * N) (N ^ 2 + 1) 0 ↔ N ^ 2 < x ∧ x < (N + 1) ^ 2 := by
    intro x
    rw [waveInterval, Finset.mem_Ico]
    have e : (0 + 1) * (2 * N) + (N ^ 2 + 1) = (N + 1) ^ 2 := by ring
    rw [e, zero_mul, zero_add]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, h2⟩⟩
  constructor
  · rintro ⟨p, hp, h1, h2⟩ hd
    exact hd p ((hsh p).mpr ⟨h1, h2⟩) hp
  · intro hlive
    by_contra hcon
    refine hlive fun x hx hxp => hcon ⟨x, hxp, ((hsh x).mp hx).1, ((hsh x).mp hx).2⟩

/-- **Exact identity (Tier 2 coupled first-ownership partition):** for `C ≤ N²`, every `C`-rough
shell element is either a shell prime or a `C`-rough composite, with no double counting. -/
theorem wsc_rough_partition {C N : ℕ} (hC : C ≤ N ^ 2) :
    roughCount C N = shellPrimeCount N + roughCompositeCount C N := by
  unfold roughCount shellPrimeCount roughCompositeCount
  have hsplit : (sqShell N).filter (fun x => C < Nat.minFac x) =
      (sqShell N).filter Nat.Prime ∪ (sqShell N).filter (fun x => C < Nat.minFac x ∧ ¬ Nat.Prime x) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨hx, hc⟩
      by_cases hp : Nat.Prime x
      · exact Or.inl ⟨hx, hp⟩
      · exact Or.inr ⟨hx, hc, hp⟩
    · rintro (⟨hx, hp⟩ | ⟨hx, hc, _⟩)
      · refine ⟨hx, ?_⟩
        rw [hp.minFac_eq]
        exact lt_of_le_of_lt hC (Finset.mem_Ioo.mp hx).1
      · exact ⟨hx, hc⟩
  rw [hsplit, Finset.card_union_of_disjoint]
  exact Finset.disjoint_left.mpr fun x h1 h2 =>
    (Finset.mem_filter.mp h2).2.2 (Finset.mem_filter.mp h1).2

/-- **Exact identity (Tier 4 cube collapse):** if `(N + 1)^2 ≤ (C + 1)^3`, every `C`-rough composite
`x` in the shell is `q * u` with `q = minFac x ≤ u`, both prime. -/
theorem wsc_cube_collapse {C N x : ℕ} (hcube : (N + 1) ^ 2 ≤ (C + 1) ^ 3) (hx : x ∈ sqShell N)
    (hc : C < Nat.minFac x) (hnp : ¬ Nat.Prime x) :
    Nat.Prime (Nat.minFac x) ∧ Nat.Prime (x / Nat.minFac x) ∧ Nat.minFac x ≤ x / Nat.minFac x ∧
      x = Nat.minFac x * (x / Nat.minFac x) := by
  obtain ⟨hlo, hhi⟩ := Finset.mem_Ioo.mp hx
  have hx2 : 2 ≤ x := by nlinarith
  obtain ⟨hqP, hqsq⟩ := wsc_minFac_sq_le hx2 hnp
  set q := Nat.minFac x
  have hxe : x = q * (x / q) := (Nat.mul_div_cancel' (Nat.minFac_dvd x)).symm
  have hqu : q ≤ x / q := (Nat.le_div_iff_mul_le hqP.pos).mpr hqsq
  refine ⟨hqP, ?_, hqu, hxe⟩
  by_contra hu
  have hu2 : 2 ≤ x / q := le_trans hqP.two_le hqu
  obtain ⟨hmP, hmsq⟩ := wsc_minFac_sq_le hu2 hu
  have hmdvd : Nat.minFac (x / q) ∣ x := dvd_trans (Nat.minFac_dvd _) (Nat.div_dvd_of_dvd (Nat.minFac_dvd x))
  have hqm : q ≤ Nat.minFac (x / q) := Nat.minFac_le_of_dvd hmP.two_le hmdvd
  have hq1 : C + 1 ≤ q := hc
  have h3 : q * (q * q) ≤ x := by
    calc q * (q * q) ≤ q * (Nat.minFac (x / q) * Nat.minFac (x / q)) :=
          Nat.mul_le_mul_left q (Nat.mul_le_mul hqm hqm)
      _ ≤ q * (x / q) := Nat.mul_le_mul_left q hmsq
      _ = x := hxe.symm
  have hC3 : (C + 1) ^ 3 ≤ q * (q * q) := by
    rw [show (C + 1) ^ 3 = (C + 1) * ((C + 1) * (C + 1)) by ring]
    exact Nat.mul_le_mul hq1 (Nat.mul_le_mul hq1 hq1)
  linarith

/-- **Exact identity (Tier 2 barrier):** for every `N ≥ 1` the uncoupled window caps of the three
primes `2, 3, 5` alone already reach the shell size `2N`. Hence no certificate of the form
`∑_{q ≤ N} cap_q < 2N` (uncoupled additive caps, `T02` style) can ever exhibit a shell prime. -/
theorem wsc_uncoupled_cap_barrier (N : ℕ) (hN : 1 ≤ N) :
    2 * N ≤ ((2 * N - 1) / 2 + 1) + ((2 * N - 1) / 3 + 1) + ((2 * N - 1) / 5 + 1) := by
  have hL : 2 * N - 1 + 1 = 2 * N := Nat.sub_add_cancel (by linarith)
  have d2 := Nat.div_add_mod (2 * N - 1) 2
  have d3 := Nat.div_add_mod (2 * N - 1) 3
  have d5 := Nat.div_add_mod (2 * N - 1) 5
  have m2 := Nat.mod_lt (2 * N - 1) (by norm_num : 0 < 2)
  have m3 := Nat.mod_lt (2 * N - 1) (by norm_num : 0 < 3)
  have m5 := Nat.mod_lt (2 * N - 1) (by norm_num : 0 < 5)
  linarith

/-! ## Section 4: The cube cut and the isolated remaining inequality (Outcome B) -/

theorem wsc_cube_cut_exists (N : ℕ) : ∃ c, (N + 1) ^ 2 ≤ (c + 1) ^ 3 :=
  ⟨N, by nlinarith [Nat.zero_le N]⟩

/-- Minimal cube cut `C₃(N) = min {c : (N + 1)^2 ≤ (c + 1)^3}`. -/
def cubeCut (N : ℕ) : ℕ := Nat.find (wsc_cube_cut_exists N)

theorem wsc_cubeCut_spec (N : ℕ) : (N + 1) ^ 2 ≤ (cubeCut N + 1) ^ 3 :=
  Nat.find_spec (wsc_cube_cut_exists N)

theorem wsc_cubeCut_le (N : ℕ) : cubeCut N ≤ N :=
  Nat.find_min' _ (by nlinarith [Nat.zero_le N])

/-- **The single isolated remaining inequality.** In the open shell `(N², (N+1)²)`, the
`C₃(N)`-rough composites (all of them cube-cut semiprimes `q * u`, `wsc_cube_collapse`) are
strictly fewer than the `C₃(N)`-rough numbers. -/
def CubeRoughSemiprimeDeficit (N : ℕ) : Prop :=
  roughCompositeCount (cubeCut N) N < roughCount (cubeCut N) N

/-- **Exact identity (minimality):** for every `N ≥ 1`, the deficit at `N` is equivalent to Legendre
at `N`, so no strictly weaker per-shell hypothesis in this coordinate can suffice. -/
theorem wsc_deficit_iff_legendre {N : ℕ} (hN : 1 ≤ N) :
    CubeRoughSemiprimeDeficit N ↔ ∃ p, Nat.Prime p ∧ N ^ 2 < p ∧ p < (N + 1) ^ 2 := by
  have hC : cubeCut N ≤ N ^ 2 := le_trans (wsc_cubeCut_le N) (by nlinarith)
  rw [wsc_legendre_iff_shellPrime, CubeRoughSemiprimeDeficit, wsc_rough_partition hC]
  constructor
  · intro h
    by_contra h0
    rw [not_lt, Nat.le_zero] at h0
    rw [h0, zero_add] at h
    exact lt_irrefl _ h
  · intro h
    linarith

/-- **Conditional receiver (Tier 4 dispersion interface):** a rational dispersion ratio
`θ = num / den < 1` with `den * roughComposite ≤ num * rough`, together with positivity of the
`C₃`-rough count, discharges the deficit at `N`. These are exactly the two analytic inputs
(Type-II bilinear dispersion and a short-shell rough lower bound) that remain open. -/
theorem wsc_deficit_of_dispersion {N num den : ℕ} (hθ : num < den)
    (hR : 0 < roughCount (cubeCut N) N)
    (hdisp : den * roughCompositeCount (cubeCut N) N ≤ num * roughCount (cubeCut N) N) :
    CubeRoughSemiprimeDeficit N := by
  unfold CubeRoughSemiprimeDeficit
  by_contra h
  rw [not_lt] at h
  have h1 := Nat.mul_le_mul_left den h
  have h2 : num * roughCount (cubeCut N) N < den * roughCount (cubeCut N) N :=
    Nat.mul_lt_mul_of_pos_right hθ hR
  linarith

/-- **Conditional receiver (Outcome B closure):** the isolated deficit for every `N ≥ 2` implies
Legendre for every `N ≥ 1`. -/
theorem wsc_legendre_all_of_deficit (H : ∀ N, 2 ≤ N → CubeRoughSemiprimeDeficit N) :
    ∀ N : ℕ, 1 ≤ N → ∃ p : ℕ, Nat.Prime p ∧ N ^ 2 < p ∧ p < (N + 1) ^ 2 := by
  intro N hN
  rcases Nat.lt_or_ge N 2 with h | h
  · have hN1 : N = 1 := le_antisymm (Nat.lt_succ_iff.mp h) hN
    subst hN1
    exact ⟨2, Nat.prime_two, by norm_num, by norm_num⟩
  · exact (wsc_deficit_iff_legendre hN).mp (H N h)

/-- **Conditional receiver (native `#172` route):** a wave-survival schedule covering every `N ≥ 2`
(anchor `A ≥ 2`, waves `[1, L)` live, handoff threshold `(B - 1)^2 + 1 ≤ A (L - 1) + δ`, and
`A ≤ N ≤ nMaxHorizon A δ L`) yields Legendre for every `N ≥ 1`. -/
theorem wsc_legendre_all_of_wave_schedule
    (H : ∀ N, 2 ≤ N → ∃ A δ L B, 2 ≤ A ∧ A < B ∧ δ < A ∧ 1 ≤ L ∧
      (B - 1) * (B - 1) + 1 ≤ A * (L - 1) + δ ∧ (∀ j, 1 ≤ j → j < L → ¬ waveIsDead A δ j) ∧
      A ≤ N ∧ N ≤ nMaxHorizon A δ L) :
    ∀ N : ℕ, 1 ≤ N → ∃ p : ℕ, Nat.Prime p ∧ N ^ 2 < p ∧ p < (N + 1) ^ 2 := by
  intro N hN
  rcases Nat.lt_or_ge N 2 with h | h
  · have hN1 : N = 1 := le_antisymm (Nat.lt_succ_iff.mp h) hN
    subst hN1
    exact ⟨2, Nat.prime_two, by norm_num, by norm_num⟩
  · obtain ⟨A, δ, L, B, hA, hAB, hδ, hL, hho, hlive, hAN, hNM⟩ := H N h
    obtain ⟨-, hrest⟩ := wave_to_wave_handoff_legendre hA hAB hδ hL hho hlive
    obtain ⟨_, _, _, _, p, hp, h1, h2⟩ := hrest N hAN hNM
    exact ⟨p, hp, by rw [sq]; exact h1, by rw [sq]; exact h2⟩

/-- **Exact identity (route equivalence):** the deficit hypothesis and the shell-wave liveness
hypothesis are the same statement, shell by shell. -/
theorem wsc_deficit_iff_shell_wave_live {N : ℕ} (hN : 1 ≤ N) :
    CubeRoughSemiprimeDeficit N ↔ ¬ waveIsDead (2 * N) (N ^ 2 + 1) 0 :=
  (wsc_deficit_iff_legendre hN).trans (wsc_legendre_iff_shell_wave_live N)

end

end ExactFlickerTheorem.Research.CleanRoom.WaveSurvivalClosure
