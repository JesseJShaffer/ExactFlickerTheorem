import Goldbach.Research.PairedContinuation.FactorialCosetOMCRatchet

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.Support.MURAndShieldArchiveBridges

open ExactFlickerTheorem.PrimePulseGenerator.FactorialPrimorialGeneratorSource
  (factorialExec)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.Mod12SquareImmunityAndF37
  (HasGoldbachPair)

/-!
# Support Bridges: MUR, Fixed-Leg Anti-Shield, Vertical Shield & `P_{n+1}` Archive Results

Staged in `Goldbach/Research/PairedContinuation/Support/` (pure discrete `ℕ`/`ℤ`, `< 900` lines,
zero forbidden tokens/overrides) for selective future wiring:
1. **Fixed-Prime-Leg Anti-Shield Noncollision (`Step 22–23`):**
   On any prime leg bank `A` of diameter `< 2 * q_min`, distinct complements `E - a, E - b`
   cannot share an odd prime owner `q ≥ q_min`, giving `#prime_complements ≥ |A| - |Q_pool|`.
2. **Exact `R1–R10` Four-Slack Species-Credit Decomposition (`Step 262 Review`):**
   Losslessly expresses `L + C_SQ1 + C_P2 - Q_SQ1 - Q_P2 = P - (c + e₁ + a₁ + b₁ + e₂ + a₂ + b₂)`
   with all seven slack terms nonnegative.
3. **Same-Owner Factorial Wave Return Divisibility (`5UP MUR HPC Flicker` §8):**
   Between aligned factorial Wave segments `j` and `j + h`, an external prime `q > N` can divide
   both `j * N! + u` and `(j + h) * N! + u` only when `q ∣ h`.
4. **Deterministic Finite-`Q` Discrepancy Cancellation & Cyclic Max-Gap Survival (`Deterministic MUR`):**
   Complete-period cancellation `L * C(hL + r) - D * (hL + r) = L * C(r) - D * r` and exact
   cyclic max-gap guarantee across all starting phases.
5. **Vertical Shield Prime-Power Period Compression & Squarefree-Core Parity (`Vertical Shield`):**
   Exact period `T = p ^ (j - v_p(A))` compressing to `1` when `j ≤ v_p(A)`, plus valuation-parity
   invariance `(c^2 * N).factorization p % 2 = N.factorization p % 2`.
6. **`P_{n+1}` V12 Midpoint-Saturation Coverage & V17 Mutually Exclusive Fibonacci Locks:**
   Exact activation/overlap split `A_{j+1} + O_{j+1} = |B_{j+1}|` and coprimality of consecutive
   Fibonacci terms forcing midpoint phase-lock `q ∣ F_k` and persistence `q ∣ F_{k-1}` to be disjoint.
-/

-- ============================================================================
-- Section 1: Fixed-Prime-Leg Anti-Shield Noncollision (`Step 22–23`)
-- ============================================================================

/-- **`Step 22` Fixed-Leg Noncollision Lemma:**
    If an odd prime `q` divides two distinct complements `E - a` and `E - b` (`a < b ≤ E`)
    where `a` and `b` have the same parity, then `2 * q ∣ (b - a)` and `2 * q ≤ b - a`. -/
theorem fixedLeg_no_shared_large_prime_owner {E a b q : ℕ}
    (hlt : a < b) (hbE : b ≤ E) (hpar : a % 2 = b % 2)
    (hq_odd : q % 2 = 1) (ha : q ∣ (E - a)) (hb : q ∣ (E - b)) :
    2 * q ∣ (b - a) ∧ 2 * q ≤ b - a := by
  have hsub : (E - a) - (E - b) = b - a := by
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt hlt)
    obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le hbE
    rw [he, hd, Nat.add_sub_cancel_left (a + d) e, Nat.add_sub_cancel_left a d,
        Nat.add_assoc a d e, Nat.add_sub_cancel_left a (d + e), Nat.add_sub_cancel d e]
  have hq_dvd : q ∣ (b - a) := hsub ▸ Nat.dvd_sub ha hb
  have h2_dvd : 2 ∣ (b - a) := by
    refine ⟨b / 2 - a / 2, ?_⟩
    calc b - a = (2 * (b / 2) + b % 2) - (2 * (a / 2) + a % 2) := by
            rw [Nat.div_add_mod b 2, Nat.div_add_mod a 2]
      _ = (2 * (b / 2) + b % 2) - (2 * (a / 2) + b % 2) := by rw [hpar]
      _ = 2 * (b / 2) - 2 * (a / 2) := Nat.add_sub_add_right (2 * (b / 2)) (b % 2) (2 * (a / 2))
      _ = 2 * (b / 2 - a / 2) := (Nat.mul_sub_left_distrib 2 (b / 2) (a / 2)).symm
  have hcop : Nat.Coprime 2 q := by
    rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
    intro h2
    have h0 : q % 2 = 0 := Nat.mod_eq_zero_of_dvd h2
    rw [hq_odd] at h0
    exact Nat.one_ne_zero h0
  have h2q_dvd : 2 * q ∣ (b - a) := hcop.mul_dvd_of_dvd_of_dvd h2_dvd hq_dvd
  have hpos_ba : 0 < b - a := Nat.sub_pos_of_lt hlt
  exact ⟨h2q_dvd, Nat.le_of_dvd hpos_ba h2q_dvd⟩

/-- **`Step 23` Diameter-to-Owner Injection & Prime-Complement Margin Bound:**
    Let `A` be any finite set of odd prime legs `a ≤ E / 2` with diameter `< 2 * q_min`.
    If every composite complement `E - a` (`a ∈ A`) has its LPF inside an odd owner pool `Q_pool`
    with `∀ q ∈ Q_pool, q_min ≤ q`, then the LPF map is injective on composite complements, yielding
    `|A| ≤ |{a ∈ A : Prime(E - a)}| + |Q_pool|` (so `|Q_pool| < |A| → HasGoldbachPair E`). -/
theorem fixedLeg_prime_complement_lower_bound {E q_min : ℕ} (A Q_pool : Finset ℕ)
    (hA_pr : ∀ a ∈ A, a.Prime ∧ a % 2 = 1 ∧ 2 ≤ a ∧ a ≤ E / 2)
    (hE_lo : 4 ≤ E)
    (hdiam : ∀ a ∈ A, ∀ b ∈ A, a < b → b - a < 2 * q_min)
    (hQ_pool : ∀ q ∈ Q_pool, q_min ≤ q ∧ q % 2 = 1)
    (hcover : ∀ a ∈ A, ¬ (E - a).Prime → (E - a).minFac ∈ Q_pool) :
    A.card ≤ (A.filter (fun a => (E - a).Prime)).card + Q_pool.card ∧
    (Q_pool.card < A.card → HasGoldbachPair E) := by
  have _ := hE_lo
  set A_pr := A.filter (fun a => (E - a).Prime)
  set A_cp := A.filter (fun a => ¬ (E - a).Prime)
  have hdisj : Disjoint A_pr A_cp := by
    rw [Finset.disjoint_left]
    intro a h1 h2
    exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  have hunion : A_pr ∪ A_cp = A := by
    ext a
    simp only [A_pr, A_cp, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨ha, _⟩ | ⟨ha, _⟩) <;> exact ha
    · intro ha; by_cases hp : (E - a).Prime
      · exact Or.inl ⟨ha, hp⟩
      · exact Or.inr ⟨ha, hp⟩
  have hsplit : A_pr.card + A_cp.card = A.card := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hinj : Set.InjOn (fun a => (E - a).minFac) (A_cp : Set ℕ) := by
    intro a ha b hb heq
    obtain ⟨haA, ha_np⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp ha)
    obtain ⟨hbA, _⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hb)
    set q := (E - a).minFac
    have hq_mem : q ∈ Q_pool := hcover a haA ha_np
    obtain ⟨hq_ge, hq_odd⟩ := hQ_pool q hq_mem
    have hqa : q ∣ (E - a) := Nat.minFac_dvd (E - a)
    have hqb : q ∣ (E - b) := by
      have : q = (E - b).minFac := heq
      rw [this]; exact Nat.minFac_dvd (E - b)
    obtain ⟨_, ha_odd, _, ha_half⟩ := hA_pr a haA
    obtain ⟨_, hb_odd, _, hb_half⟩ := hA_pr b hbA
    have haE : a ≤ E := Nat.le_trans ha_half (Nat.div_le_self E 2)
    have hbE : b ≤ E := Nat.le_trans hb_half (Nat.div_le_self E 2)
    rcases lt_trichotomy a b with hlt | rfl | hgt
    · have hle := (fixedLeg_no_shared_large_prime_owner hlt hbE (ha_odd.trans hb_odd.symm) hq_odd hqa hqb).2
      have hlt' := hdiam a haA b hbA hlt
      exact False.elim (Nat.lt_irrefl _ (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.mul_le_mul_left 2 hq_ge) hle) hlt'))
    · rfl
    · have hle := (fixedLeg_no_shared_large_prime_owner hgt haE (hb_odd.trans ha_odd.symm) hq_odd hqb hqa).2
      have hlt' := hdiam b hbA a haA hgt
      exact False.elim (Nat.lt_irrefl _ (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.mul_le_mul_left 2 hq_ge) hle) hlt'))
  have hmaps : Set.MapsTo (fun a => (E - a).minFac) (A_cp : Set ℕ) (Q_pool : Set ℕ) := by
    intro a ha
    obtain ⟨haA, ha_np⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp ha)
    exact Finset.mem_coe.mpr (hcover a haA ha_np)
  have hcp_le : A_cp.card ≤ Q_pool.card := Finset.card_le_card_of_injOn _ hmaps hinj
  refine ⟨by linarith, fun hlt => ?_⟩
  have hpos : 0 < A_pr.card := by linarith
  obtain ⟨a, ha⟩ := Finset.card_pos.mp hpos
  obtain ⟨haA, hcomp_pr⟩ := Finset.mem_filter.mp ha
  obtain ⟨ha_pr, _, ha2, haM⟩ := hA_pr a haA
  exact ⟨a, ha2, haM, ha_pr, hcomp_pr⟩

-- ============================================================================
-- Section 2: Exact `R1–R10` Four-Slack Species-Credit Decomposition (`Step 262`)
-- ============================================================================

/-- **`Step 262` Exact Four-Slack Identity:**
    Given screened carrier `|K| = P + S₁ + S₂`, catalogs `Hᵢ = Tᵢ + Rᵢ` covering `Sᵢ ≤ Tᵢ`,
    row caps `Qᵢ ≥ Hᵢ`, rejection credit floors `Cᵢ ≤ Rᵢ`, and carrier lower bound `L ≤ |K|`,
    every loss in the credit inequality decomposes exactly into seven nonnegative integer slacks. -/
theorem r1_r10_four_slack_identity
    {K P S₁ S₂ H₁ H₂ T₁ T₂ R₁ R₂ Q₁ Q₂ C₁ C₂ L : ℤ}
    (hK : K = P + S₁ + S₂)
    (hH₁ : H₁ = T₁ + R₁) (hH₂ : H₂ = T₂ + R₂)
    (hL : L ≤ K) (hT₁ : S₁ ≤ T₁) (hT₂ : S₂ ≤ T₂)
    (hQ₁ : H₁ ≤ Q₁) (hQ₂ : H₂ ≤ Q₂)
    (hC₁ : C₁ ≤ R₁) (hC₂ : C₂ ≤ R₂) :
    let c := K - L
    let e₁ := T₁ - S₁
    let e₂ := T₂ - S₂
    let a₁ := Q₁ - H₁
    let a₂ := Q₂ - H₂
    let b₁ := R₁ - C₁
    let b₂ := R₂ - C₂
    0 ≤ c ∧ 0 ≤ e₁ ∧ 0 ≤ e₂ ∧ 0 ≤ a₁ ∧ 0 ≤ a₂ ∧ 0 ≤ b₁ ∧ 0 ≤ b₂ ∧
    L + C₁ + C₂ - Q₁ - Q₂ = P - (c + e₁ + a₁ + b₁ + e₂ + a₂ + b₂) := by
  dsimp only
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith,
    by linarith, by linarith, by linarith⟩

-- ============================================================================
-- Section 3: Same-Owner Factorial Wave Return & Square Frontier (`HPC Flicker`)
-- ============================================================================

private theorem prime_not_dvd_factorialExec {q : ℕ} (hq_pr : q.Prime) :
    ∀ N : ℕ, N < q → ¬ (q ∣ factorialExec N)
  | 0, _, hd => hq_pr.ne_one (Nat.dvd_one.mp hd)
  | k + 1, hlt, hd => by
    have hrec : factorialExec (k + 1) = (k + 1) * factorialExec k := rfl
    rw [hrec] at hd
    rcases hq_pr.dvd_mul.mp hd with hle | hfac
    · have := Nat.le_of_dvd (Nat.succ_pos k) hle
      linarith
    · exact prime_not_dvd_factorialExec hq_pr k (Nat.lt_of_succ_lt hlt) hfac

/-- **`5UP MUR HPC Flicker` §8 Same-Owner Return Divisibility Theorem:**
    For factorial anchor `A = N!` and external prime `q > N`, if `q` divides the same Prefix slot `u`
    at both Wave segments `j` and `j + h`, then necessarily `q ∣ h`. -/
theorem same_owner_wave_return_dvd {N q j h u : ℕ}
    (hq_pr : q.Prime) (hq_gt : N < q)
    (h1 : q ∣ j * factorialExec N + u)
    (h2 : q ∣ (j + h) * factorialExec N + u) :
    q ∣ h := by
  have hsub_eq : ((j + h) * factorialExec N + u) - (j * factorialExec N + u) =
      h * factorialExec N := by
    have h_eq : (j + h) * factorialExec N + u =
        (j * factorialExec N + u) + h * factorialExec N := by ring
    rw [h_eq, Nat.add_sub_cancel_left]
  have hq_mul : q ∣ h * factorialExec N := hsub_eq ▸ Nat.dvd_sub h2 h1
  rcases hq_pr.dvd_mul.mp hq_mul with hqh | hqA
  · exact hqh
  · exact False.elim (prime_not_dvd_factorialExec hq_pr N hq_gt hqA)

/-- **`5UP MUR HPC Flicker` §9 Monotone Integer Square-Frontier Envelope:**
    Between consecutive Wave segments `[jA, (j+1)A)`, the integer square-root frontier advance
    satisfies `(√((j+1)A) - √(jA)) * (√((j+1)A) + √(jA)) ≤ A + 2 * √(jA)`. -/
theorem square_frontier_integer_envelope (j A : ℕ) :
    let s₀ := Nat.sqrt (j * A)
    let s₁ := Nat.sqrt ((j + 1) * A)
    s₀ ≤ s₁ ∧ (s₁ - s₀) * (s₁ + s₀) ≤ A + 2 * s₀ := by
  dsimp only
  set s₀ := Nat.sqrt (j * A)
  set s₁ := Nat.sqrt ((j + 1) * A)
  have hle : s₀ ≤ s₁ := Nat.sqrt_le_sqrt (by nlinarith)
  have hs1_sq : s₁ * s₁ ≤ (j + 1) * A := Nat.sqrt_le ((j + 1) * A)
  have hs0_lt : j * A < (s₀ + 1) * (s₀ + 1) := Nat.lt_succ_sqrt (j * A)
  have hdiff : (s₁ - s₀) * (s₁ + s₀) = s₁ * s₁ - s₀ * s₀ := by
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
    rw [hd, Nat.add_sub_cancel_left]
    apply Nat.eq_sub_of_add_eq
    ring
  refine ⟨hle, ?_⟩
  rw [hdiff]
  have hle2 : s₁ * s₁ ≤ s₀ * s₀ + A + 2 * s₀ := by nlinarith
  exact Nat.sub_le_iff_le_add.mpr (by linarith)

-- ============================================================================
-- Section 4: Deterministic Finite-`Q` Discrepancy & Cyclic Max-Gap (`Deterministic MUR`)
-- ============================================================================

/-- Prefix survivor count `C(n) = ∑_{k < n} g(k)`. -/
def prefixCount (g : ℕ → ℕ) (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range n, g k

/-- **`5UP HPC MUR Deterministic` §4 Complete-Period Cancellation Theorem:**
    For any `L`-periodic indicator `g` with complete-period sum `D = prefixCount g L`:
    1. `prefixCount g (h * L + r) = h * D + prefixCount g r`;
    2. Integer discrepancy `L * C(hL + r) - D * (hL + r)` equals `L * C(r) - D * r` identically! -/
theorem periodic_prefix_discrepancy_cancels_full_periods {g : ℕ → ℕ} {L : ℕ}
    (hper : ∀ k, g (k + L) = g k) (h r : ℕ) :
    let D := prefixCount g L
    prefixCount g (h * L + r) = h * D + prefixCount g r ∧
    ((L : ℤ) * (prefixCount g (h * L + r) : ℤ) - (D : ℤ) * ((h * L + r : ℕ) : ℤ) =
     (L : ℤ) * (prefixCount g r : ℤ) - (D : ℤ) * (r : ℤ)) := by
  dsimp only
  set D := prefixCount g L
  have hshift : ∀ m : ℕ, prefixCount g (m + L) = prefixCount g m + D := by
    intro m
    unfold prefixCount
    rw [Finset.sum_range_add]
    congr 1
    -- Show ∑_{x < L} g(m + x) = ∑_{x < L} g(x) by induction on m
    induction m with
    | zero => simp [D, prefixCount]
    | succ m' ihm =>
      have hstep : ∑ x ∈ Finset.range L, g (m' + 1 + x) = ∑ x ∈ Finset.range L, g (m' + x) := by
        cases L with
        | zero => simp
        | succ L' =>
          have h1 : ∑ x ∈ Finset.range (L' + 1), g (m' + 1 + x) =
              (∑ x ∈ Finset.range L', g (m' + 1 + x)) + g (m' + 1 + L') := Finset.sum_range_succ _ _
          have h2 : ∑ x ∈ Finset.range (L' + 1), g (m' + x) =
              (∑ x ∈ Finset.range L', g (m' + (x + 1))) + g (m' + 0) := Finset.sum_range_succ' _ _
          rw [h1, h2]
          have hper_end : g (m' + 1 + L') = g (m' + 0) := by
            rw [show m' + 1 + L' = m' + (L' + 1) by ring, Nat.add_zero]
            exact hper m'
          have hcongr : ∑ x ∈ Finset.range L', g (m' + 1 + x) =
              ∑ x ∈ Finset.range L', g (m' + (x + 1)) :=
            Finset.sum_congr rfl (fun x _ => by rw [show m' + 1 + x = m' + (x + 1) by ring])
          rw [hper_end, hcongr]
      rw [hstep, ihm]
  have hcount : prefixCount g (h * L + r) = h * D + prefixCount g r := by
    induction h with
    | zero => simp
    | succ h' ih =>
      rw [show (h' + 1) * L + r = (h' * L + r) + L by ring, hshift, ih]
      ring
  refine ⟨hcount, ?_⟩
  rw [hcount]
  push_cast
  ring

/-- **`5UP HPC MUR Deterministic` §8.4 Cyclic Max-Gap Interval Survival Certificate:**
    If an `L`-periodic mask `g` hits a survivor within `G` steps from every residue `s₀ < L`,
    then EVERY physical interval `[s, s + G)` at arbitrarily distant `s` contains a survivor! -/
theorem cyclic_max_gap_forces_survivor {g : ℕ → ℕ} {L G : ℕ}
    (hL : 0 < L)
    (hper : ∀ k, g (k + L) = g k)
    (hgap : ∀ s₀ < L, ∃ d < G, g (s₀ + d) = 1) :
    ∀ s : ℕ, ∃ k ∈ Finset.Ico s (s + G), g k = 1 := by
  have hmod : ∀ n, g n = g (n % L) := by
    intro n
    have hdiv := Nat.div_add_mod n L
    have hmul : ∀ q r, g (q * L + r) = g r := by
      intro q r
      induction q with
      | zero => simp
      | succ q' ih => rw [show (q' + 1) * L + r = (q' * L + r) + L by ring, hper, ih]
    conv_lhs => rw [← hdiv, Nat.mul_comm L (n / L)]
    exact hmul (n / L) (n % L)
  intro s
  obtain ⟨d, hd, hhit⟩ := hgap (s % L) (Nat.mod_lt s hL)
  refine ⟨s + d, Finset.mem_Ico.mpr ⟨Nat.le_add_right s d, Nat.add_lt_add_left hd s⟩, ?_⟩
  rw [hmod (s + d), ← hhit, hmod (s % L + d)]
  congr 1
  rw [Nat.add_mod (s % L) d, Nat.mod_mod, ← Nat.add_mod]

-- ============================================================================
-- Section 5: Vertical Shield Period Compression & Valuation Parity
-- ============================================================================

/-- **`5UP MUR Vertical Shield` §11 Prime-Power Period Compression Law:**
    Under anchor `A` with `α = A.factorization p`, prime-power layer `p ^ j` repeats with
    exact compressed period `T = p ^ (j - α)` (collapsing to `T = 1` whenever `j ≤ α`). -/
theorem vertical_shield_prime_power_period (p A j : ℕ) :
    let α := A.factorization p
    let T := p ^ (j - α)
    p ^ j ∣ T * A ∧
    (j ≤ α → T = 1) ∧
    (∀ k Δ : ℕ, (k + T) * A + Δ ≡ k * A + Δ [MOD p ^ j]) := by
  dsimp only
  set α := A.factorization p
  set T := p ^ (j - α)
  have hord : p ^ α ∣ A := Nat.ordProj_dvd A p
  have hpow : p ^ j ∣ T * A := by
    have hle : j ≤ (j - α) + α := by
      rcases le_or_gt α j with h | h
      · exact le_of_eq (Nat.sub_add_cancel h).symm
      · exact Nat.le_trans (Nat.le_of_lt h) (Nat.le_add_left α (j - α))
    have hd1 : p ^ j ∣ p ^ ((j - α) + α) := Nat.pow_dvd_pow p hle
    have hd2 : p ^ ((j - α) + α) ∣ T * A := by
      rw [pow_add]
      exact Nat.mul_dvd_mul_left T hord
    exact dvd_trans hd1 hd2
  refine ⟨hpow, fun hle => by simp [T, Nat.sub_eq_zero_of_le hle], fun k Δ => ?_⟩
  have heq : (k + T) * A + Δ = (k * A + Δ) + T * A := by ring
  rw [heq]
  obtain ⟨m, hm⟩ := hpow
  rw [hm]
  exact Nat.ModEq.add_left (k * A + Δ) (Nat.modEq_zero_iff_dvd.mpr ⟨m, rfl⟩)

/-- **`5UP MUR Vertical Shield` §13 Square-Multiplier Valuation Parity Invariance:**
    Multiplying any `N > 0` by a nonzero square `c ^ 2` preserves every prime valuation modulo `2`. -/
theorem square_multiplier_valuation_parity {c N p : ℕ} (hc : 0 < c) (hN : 0 < N) :
    (c ^ 2 * N).factorization p % 2 = N.factorization p % 2 := by
  have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.ne_of_gt hc)
  rw [Nat.factorization_mul hc2 (Nat.ne_of_gt hN), Finsupp.add_apply,
    Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
    Nat.add_comm, Nat.add_mul_mod_self_left]

-- ============================================================================
-- Section 6: `P_{n+1}` V12 Midpoint Saturation & V17 Fibonacci Index Locks
-- ============================================================================

/-- **`P_{n+1}` V12 Midpoint-Saturation Coverage Activation/Overlap Identity:** -/
theorem midpoint_saturation_coverage_identity (C B : Finset ℕ) :
    (B \ C).card + (B ∩ C).card = B.card ∧
    (C ∪ B).card = C.card + (B \ C).card := by
  refine ⟨Finset.card_sdiff_add_card_inter B C, ?_⟩
  have hu : C ∪ B = C ∪ (B \ C) := by
    ext x; simp only [Finset.mem_union, Finset.mem_sdiff]; tauto
  have hd : Disjoint C (B \ C) := disjoint_sdiff_self_right
  rw [hu, Finset.card_union_of_disjoint hd]

/-- Pure discrete Fibonacci sequence `F_0 = 0, F_1 = 1, F_{n+2} = F_{n+1} + F_n`. -/
def fibNat : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n + 2 => fibNat (n + 1) + fibNat n

theorem fibNat_zero : fibNat 0 = 0 := rfl
theorem fibNat_one : fibNat 1 = 1 := rfl
theorem fibNat_two : fibNat 2 = 1 := rfl
theorem fibNat_add_two (n : ℕ) : fibNat (n + 2) = fibNat (n + 1) + fibNat n := rfl

private theorem fibNat_pos_succ : ∀ k : ℕ, 0 < fibNat (k + 1)
  | 0 => by norm_num [fibNat]
  | j + 1 => by
    rw [fibNat_add_two]
    exact Nat.add_pos_left (fibNat_pos_succ j) _

theorem fibNat_pos {n : ℕ} (hn : 0 < n) : 0 < fibNat n := by
  cases n with
  | zero => exact False.elim (Nat.lt_irrefl 0 hn)
  | succ k => exact fibNat_pos_succ k

/-- Consecutive Fibonacci numbers are coprime (`Nat.Coprime (fibNat n) (fibNat (n + 1))`). -/
theorem fib_consecutive_coprime : ∀ n : ℕ, Nat.Coprime (fibNat n) (fibNat (n + 1))
  | 0 => by simp [fibNat]
  | n + 1 => by
    rw [fibNat_add_two]
    have ih := fib_consecutive_coprime n
    unfold Nat.Coprime at ih ⊢
    rw [Nat.gcd_comm]
    have h1 : Nat.gcd (fibNat (n + 1) + fibNat n) (fibNat (n + 1)) ∣ fibNat n :=
      (Nat.dvd_add_right (Nat.gcd_dvd_right _ _)).mp (Nat.gcd_dvd_left _ _)
    have h2 : Nat.gcd (fibNat (n + 1) + fibNat n) (fibNat (n + 1)) ∣
        Nat.gcd (fibNat n) (fibNat (n + 1)) :=
      Nat.dvd_gcd h1 (Nat.gcd_dvd_right _ _)
    rw [ih] at h2
    exact Nat.dvd_one.mp h2

/-- **`P_{n+1}` V17 Mutually Exclusive Fibonacci Phase-Lock vs. Temporal Persistence:**
    For any prime `q` and Fibonacci index `k`, midpoint in-phase lock (`q ∣ F_{k+1}`) and
    temporal strike persistence (`q ∣ F_k`) can NEVER hold simultaneously. -/
theorem fibonacci_midpoint_lock_disjoint_persistence {q k : ℕ} (hq : q.Prime) :
    ¬ (q ∣ fibNat (k + 1) ∧ q ∣ fibNat k) := by
  rintro ⟨h1, h0⟩
  have hcop := fib_consecutive_coprime k
  exact hq.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd h0 h1)


end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.Support.MURAndShieldArchiveBridges
