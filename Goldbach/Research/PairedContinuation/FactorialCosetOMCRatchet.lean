import Goldbach.Research.PairedContinuation.Mod12ZeroOverlapChildMUR

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.FactorialCosetOMCRatchet

open ExactFlickerTheorem.PrimePulseGenerator.FactorialPrimorialGeneratorSource
  (factorialExec factorialExec_pos_and_dvd derivedGeneratorFinset
   mem_derivedGeneratorFinset_iff_prime primorialUpTo)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.Mod12SquareImmunityAndF37
  (IsCarrierPrime HasGoldbachPair)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.Mod12ZeroOverlapChildMUR
  (goldbach_prefix_through_223093290)

/-!
# Jesse's `J1` Pure `PA-PA` Factorial Coset OMC Engine, One-Arm Ratchet Repeating Middle
  & Mirrored Void-Cardinality Equivalence (`Appendix A.1, A.3–A.7, A.9`)

Strict `LAW-5`-clean (`< 900` lines, pure `ℕ`/`ℤ`, zero forbidden tactics/overrides) formalization:
1. **`A.1` Pure Integer-Division Pulses (`TwoP-Rule`):** `depthPulseNat`, `valSelectorNat`,
   and exact divisibility/valuation equivalences with zero `gcd` and zero sieves.
2. **`A.3` & `A.4` Exact Wave-Segment Transform `Φ_{0 → t}^{PA}` & Clipped RASTER:**
   100%-exact prime recognition on every Wave Segment `[t·N!, (t+1)·N!)` up to `(N!)^2 - 1`.
3. **`A.5` Pure `PA-PA` 6-Cardinality Conservation, Disjoint LPF First-Ownership & Chiral `χ₄`:**
   Exact partition `|P_low| = W(E) + |A_miss|`, `W(E) + |W_win| = |P_low| + |P_up| + |CC|`,
   zero-double-counting disjoint LPF slices `∑ |H_q^{LPF}| = |A_miss|`, and mod-4 Catalan sign split.
4. **`A.6` `StepOMC` Regime Promotion Invariants:** Self-contained Wave-0 promotion
   `⌊√((N+1)!)⌋ < N!` (`N ≥ 4`), `4·N! ≤ ((N-1)!)^2` (`N ≥ 5`), and `6·N! ≤ ((N-1)!)^2` (`N ≥ 6`).
5. **`A.7` One-Arm Ratchet Repeating Middle Core:** Both Midpoint (inside-out `R_new[k+j] = R_old[j]`,
   growing core `[H/4, 3H/4]`) and Extremis (outside-in `F_ext` invariant, `R_ext` overlap, pure
   `ℕ`-safe Reverse-Step Transpose).
6. **`A.9` Mirrored OMC Void-Cardinality Polynomial & `#128` Square-Shell Linear Collapse:**
   Exact `[u^0] F_{P_E}^{OMC} = W(E)` identity and sub-cubic square-shell linear collapse.
7. **Exact 3-Way Survival Equivalence & Factorial-Coset-Anchored Capstone:**
   Anchored strictly at exact factorial/primorial coset steps `(6!)^2 = 518,400`, `(7!)^2 = 25,401,600`,
   and `23# = 223,092,870`, with the stepping survival condition typed as a clean `Prop` hypothesis.
-/

private theorem card_filter_add_not {α : Type*} [DecidableEq α] (s : Finset α)
    (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter (fun x => ¬ p x)).card = s.card := by
  have hdisj : Disjoint (s.filter p) (s.filter (fun x => ¬ p x)) := by
    apply Finset.disjoint_left.mpr
    intro a h1 h2
    exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  have hunion : s.filter p ∪ s.filter (fun x => ¬ p x) = s := by
    ext a
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨ha, _⟩ | ⟨ha, _⟩) <;> exact ha
    · intro ha; by_cases hp : p a
      · exact Or.inl ⟨ha, hp⟩
      · exact Or.inr ⟨ha, hp⟩
  rw [← Finset.card_union_of_disjoint hdisj, hunion]

-- ============================================================================
-- Section 1: `A.1` Integer-Division Pulses & `A.3`/`A.4`/`A.6` Factorial Cosets
-- ============================================================================

/-- Pure integer-division depth pulse `D_{p,e}(x) = ⌊x / p^e⌋ - ⌊(x - 1) / p^e⌋` (`A.1`). -/
def depthPulseNat (p e x : ℕ) : ℕ :=
  x / p ^ e - (x - 1) / p ^ e

/-- Exact valuation selector `V_{p,e}(x) = D_{p,e}(x) - D_{p,e+1}(x)` (`A.1`). -/
def valSelectorNat (p e x : ℕ) : ℕ :=
  depthPulseNat p e x - depthPulseNat p (e + 1) x

private theorem div_sub_pred_div_of_dvd {m x : ℕ} (hm : 0 < m) (hx : 1 ≤ x) (hd : m ∣ x) :
    x / m - (x - 1) / m = 1 := by
  rcases hd with ⟨k, rfl⟩
  have hk1 : 1 ≤ k := by
    cases k with
    | zero => simp at hx
    | succ j => exact Nat.succ_le_succ (Nat.zero_le j)
  have h1 : m * k / m = k := Nat.mul_div_right k hm
  have h2 : (m * k - 1) / m = k - 1 := by
    have hmul : m * (k - 1) + m = m * k := by
      calc m * (k - 1) + m = m * ((k - 1) + 1) := by ring
      _ = m * k := by rw [Nat.sub_add_cancel hk1]
    have hrew : m * k - 1 = m * (k - 1) + (m - 1) := by lia
    rw [hrew, Nat.mul_add_div hm, Nat.div_eq_of_lt (Nat.sub_lt hm Nat.zero_lt_one), Nat.add_zero]
  rw [h1, h2]
  lia

private theorem div_sub_pred_div_of_not_dvd {m x : ℕ} (hm : 0 < m) (hx : 1 ≤ x) (hnd : ¬ (m ∣ x)) :
    x / m - (x - 1) / m = 0 := by
  have hrem_pos : 1 ≤ x % m := by
    cases h : x % m with
    | zero => exact False.elim (hnd (Nat.dvd_of_mod_eq_zero h))
    | succ r => exact Nat.succ_le_succ (Nat.zero_le r)
  have hrem_lt : x % m < m := Nat.mod_lt x hm
  have hdiv : x = m * (x / m) + x % m := (Nat.div_add_mod x m).symm
  have hpred : x - 1 = m * (x / m) + (x % m - 1) := by lia
  have hlt_rem : x % m - 1 < m := by lia
  have hq : (x - 1) / m = x / m := by
    rw [hpred, Nat.mul_add_div hm, Nat.div_eq_of_lt hlt_rem, Nat.add_zero]
  rw [hq, Nat.sub_self]

theorem depthPulseNat_eq_one_iff_dvd {p e x : ℕ} (hp : 1 ≤ p) (hx : 1 ≤ x) :
    depthPulseNat p e x = 1 ↔ p ^ e ∣ x := by
  have hm : 0 < p ^ e := Nat.pow_pos hp
  unfold depthPulseNat
  constructor
  · intro h
    by_contra hnd
    rw [div_sub_pred_div_of_not_dvd hm hx hnd] at h
    exact Nat.zero_ne_one h
  · intro hd
    exact div_sub_pred_div_of_dvd hm hx hd

theorem depthPulseNat_eq_zero_iff_not_dvd {p e x : ℕ} (hp : 1 ≤ p) (hx : 1 ≤ x) :
    depthPulseNat p e x = 0 ↔ ¬ (p ^ e ∣ x) := by
  have hm : 0 < p ^ e := Nat.pow_pos hp
  unfold depthPulseNat
  constructor
  · intro h hd
    rw [div_sub_pred_div_of_dvd hm hx hd] at h
    exact Nat.one_ne_zero h
  · intro hnd
    exact div_sub_pred_div_of_not_dvd hm hx hnd

theorem valSelectorNat_eq_one_iff {p e x : ℕ} (hp : 2 ≤ p) (hx : 1 ≤ x) :
    valSelectorNat p e x = 1 ↔ p ^ e ∣ x ∧ ¬ (p ^ (e + 1) ∣ x) := by
  have hp1 : 1 ≤ p := le_trans (by norm_num) hp
  unfold valSelectorNat
  by_cases hd1 : p ^ e ∣ x
  · rw [(depthPulseNat_eq_one_iff_dvd hp1 hx).mpr hd1]
    by_cases hd2 : p ^ (e + 1) ∣ x
    · rw [(depthPulseNat_eq_one_iff_dvd hp1 hx).mpr hd2]; simp [hd2]
    · rw [(depthPulseNat_eq_zero_iff_not_dvd hp1 hx).mpr hd2]; simp [hd1, hd2]
  · rw [(depthPulseNat_eq_zero_iff_not_dvd hp1 hx).mpr hd1]; simp [hd1]

/-- Wave-0 prime alphabet `𝒫_0(N!) = {p < N! : p prime}`. -/
def wave0Primes (N : ℕ) : Finset ℕ :=
  (Finset.Ico 2 (factorialExec N)).filter Nat.Prime

/-- Base coset `U_{N!} = {r ∈ [1, N!) : ∀ p ∈ derivedGeneratorFinset N, D_{p,1}(r) = 0}` (`A.3`). -/
def baseCoset (N : ℕ) : Finset ℕ :=
  (Finset.Ico 1 (factorialExec N)).filter
    (fun r => ∀ p ∈ derivedGeneratorFinset N, depthPulseNat p 1 r = 0)

/-- Exact Wave-Segment `PA`-channel operator `Φ_{0 → t}^{PA}` on `[t·N!, (t+1)·N!)` (`A.3`). -/
def waveSegmentPA (N t : ℕ) : Finset ℕ :=
  let A := factorialExec N
  let Qt := Nat.sqrt ((t + 1) * A - 1)
  ((baseCoset N).filter (fun r =>
      ∀ q ∈ wave0Primes N, N < q → q ≤ Qt → depthPulseNat q 1 (t * A + r) = 0)).image
    (fun r => t * A + r)

/-- Exact clipped `PA` RASTER window `ℛ_A[a, b)` (`A.4`). -/
def clippedWindowPA (a b : ℕ) : Finset ℕ :=
  (Finset.Ico a b).filter Nat.Prime

private theorem factorialExec_ge_six {N : ℕ} (hN : 3 ≤ N) : 6 ≤ factorialExec N := by
  induction N, hN using Nat.le_induction with
  | base => norm_num [factorialExec]
  | succ k _ ih =>
    unfold factorialExec
    nlinarith

/-- **`A.3` Wave-Segment `Φ_{0 → t}^{PA}` Exact Primality Theorem (Up to `(N!)^2 - 1`):**
    Using strictly integer-division pulses on Wave-0 primes (zero `gcd`, zero sieves),
    `waveSegmentPA N t` equals the exact prime population of `[t·N!, (t+1)·N!)` for every
    `N ≥ 3` and every wave index `1 ≤ t < N!`. -/
theorem waveSegmentPA_exact_prime_iff {N t x : ℕ}
    (hN : 3 ≤ N) (ht1 : 1 ≤ t) (htA : t < factorialExec N)
    (hlo : t * factorialExec N ≤ x) (hhi : x < (t + 1) * factorialExec N) :
    x ∈ waveSegmentPA N t ↔ Nat.Prime x := by
  set A := factorialExec N
  set Qt := Nat.sqrt ((t + 1) * A - 1)
  have hA6 : 6 ≤ A := factorialExec_ge_six hN
  have hA_pos : 0 < A := by lia
  have hxA : A ≤ x := by nlinarith
  have hx1 : 1 ≤ x := by lia
  have hQt_lt_A : Qt < A := by
    apply Nat.sqrt_lt.mpr
    have hle : (t + 1) * A ≤ A * A := Nat.mul_le_mul_right A htA
    have hpos : 0 < (t + 1) * A := Nat.mul_pos (Nat.succ_pos t) hA_pos
    lia
  constructor
  · intro hx_mem
    unfold waveSegmentPA at hx_mem
    obtain ⟨r, hr_filt, hr_eq⟩ := Finset.mem_image.mp hx_mem
    obtain ⟨hr_base, hr_ext⟩ := Finset.mem_filter.mp hr_filt
    obtain ⟨hr_ico, hr_inc⟩ := Finset.mem_filter.mp hr_base
    obtain ⟨hr1, _⟩ := Finset.mem_Ico.mp hr_ico
    by_contra hnp
    let d := x.minFac
    have hd_pr : Nat.Prime d := Nat.minFac_prime (by lia)
    have hd_dvd : d ∣ x := Nat.minFac_dvd x
    have hd_sq : d * d ≤ x := by
      simpa [pow_two] using Nat.minFac_sq_le_self (by lia) hnp
    have hd_le_Qt : d ≤ Qt := by
      apply Nat.le_sqrt.mpr
      lia
    rcases le_or_gt d N with hdN | hdgt
    · have hd_inc : d ∈ derivedGeneratorFinset N :=
        mem_derivedGeneratorFinset_iff_prime.mpr ⟨hdN, hd_pr⟩
      have hd_ndvd_r : ¬ (d ∣ r) := by
        have h := (depthPulseNat_eq_zero_iff_not_dvd hd_pr.one_le hr1).mp (hr_inc d hd_inc)
        simpa [pow_one] using h
      have hd_dvd_tA : d ∣ t * A :=
        dvd_mul_of_dvd_right ((factorialExec_pos_and_dvd N).2 d hd_pr.one_le hdN) t
      rw [← hr_eq] at hd_dvd
      exact hd_ndvd_r ((Nat.dvd_add_right hd_dvd_tA).mp hd_dvd)
    · have hd_w0 : d ∈ wave0Primes N :=
        Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hd_pr.two_le, lt_of_le_of_lt hd_le_Qt hQt_lt_A⟩, hd_pr⟩
      have hd_pulse0 : depthPulseNat d 1 (t * A + r) = 0 := hr_ext d hd_w0 hdgt hd_le_Qt
      have hd_ndvd_x : ¬ (d ∣ x) := by
        rw [hr_eq] at hd_pulse0
        have h := (depthPulseNat_eq_zero_iff_not_dvd hd_pr.one_le hx1).mp hd_pulse0
        simpa [pow_one] using h
      exact hd_ndvd_x hd_dvd
  · intro hx_pr
    let r := x - t * A
    have hr_eq : t * A + r = x := Nat.add_sub_of_le hlo
    have hr_lt : r < A := by lia
    have hr_pos : 1 ≤ r := by
      by_contra h0
      have hx_tA : x = t * A := by lia
      have h2A : 2 ∣ A := (factorialExec_pos_and_dvd N).2 2 (by norm_num) (by lia)
      have h2x : 2 ∣ x := hx_tA ▸ dvd_mul_of_dvd_right h2A t
      have h2eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hx_pr).mp h2x
      lia
    unfold waveSegmentPA
    refine Finset.mem_image.mpr ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hr_pos, hr_lt⟩, ?_⟩, ?_⟩, hr_eq⟩
    · intro p hp_inc
      obtain ⟨hpN, hp_pr⟩ := mem_derivedGeneratorFinset_iff_prime.mp hp_inc
      have hp_dvd_A : p ∣ A := (factorialExec_pos_and_dvd N).2 p hp_pr.one_le hpN
      have hp_lt_A : p < A := by
        by_cases hp2 : p = 2
        · lia
        · have h2A : 2 ∣ A := (factorialExec_pos_and_dvd N).2 2 (by norm_num) (by lia)
          have hcop : Nat.Coprime 2 p :=
            (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (fun h =>
              hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp_pr).mp h).symm)
          have h2p_le : 2 * p ≤ A := Nat.le_of_dvd hA_pos (hcop.mul_dvd_of_dvd_of_dvd h2A hp_dvd_A)
          have hp2_le : 2 ≤ p := hp_pr.two_le
          lia
      apply (depthPulseNat_eq_zero_iff_not_dvd hp_pr.one_le hr_pos).mpr
      intro hp_r
      rw [pow_one] at hp_r
      have hp_x : p ∣ x := hr_eq ▸ dvd_add (dvd_mul_of_dvd_right hp_dvd_A t) hp_r
      have hpeq := (Nat.prime_dvd_prime_iff_eq hp_pr hx_pr).mp hp_x
      lia
    · intro q hq_w0 _ _
      obtain ⟨hq_ico, hq_pr⟩ := Finset.mem_filter.mp hq_w0
      have hq_lt_A : q < A := (Finset.mem_Ico.mp hq_ico).2
      rw [hr_eq]
      apply (depthPulseNat_eq_zero_iff_not_dvd hq_pr.one_le hx1).mpr
      intro hq_x
      rw [pow_one] at hq_x
      have hqeq := (Nat.prime_dvd_prime_iff_eq hq_pr hx_pr).mp hq_x
      lia

/-- **`A.4` Exact RASTER Clip Bridge:** Clipping `Φ_{0 → t}^{PA}` to `[a, b) ⊆ [t·N!, (t+1)·N!)`
    recovers `clippedWindowPA a b` identically. -/
theorem waveSegmentPA_clip_eq {N t a b : ℕ}
    (hN : 3 ≤ N) (ht1 : 1 ≤ t) (htA : t < factorialExec N)
    (ha : t * factorialExec N ≤ a) (hb : b ≤ (t + 1) * factorialExec N) :
    (waveSegmentPA N t).filter (fun x => a ≤ x ∧ x < b) = clippedWindowPA a b := by
  ext x
  simp only [Finset.mem_filter, clippedWindowPA, Finset.mem_Ico]
  constructor
  · rintro ⟨hx_w, hax, hxb⟩
    exact ⟨⟨hax, hxb⟩, (waveSegmentPA_exact_prime_iff hN ht1 htA (le_trans ha hax) (lt_of_lt_of_le hxb hb)).mp hx_w⟩
  · rintro ⟨⟨hax, hxb⟩, hx_pr⟩
    exact ⟨(waveSegmentPA_exact_prime_iff hN ht1 htA (le_trans ha hax) (lt_of_lt_of_le hxb hb)).mpr hx_pr, hax, hxb⟩

private theorem add_one_lt_factorialExec {N : ℕ} (hN : 4 ≤ N) :
    N + 1 < factorialExec N := by
  induction N, hN using Nat.le_induction with
  | base => norm_num [factorialExec]
  | succ k _ ih =>
    unfold factorialExec
    nlinarith

/-- **`A.6` Self-Contained Wave-0 Promotion (`N ≥ 4`):** `⌊√((N + 1)!)⌋ < N!`, so every external
    prime needed to build Wave 0 of `(N + 1)!` ALREADY resides inside Wave 0 of `N!`. -/
theorem stepOMC_self_contained_promotion {N : ℕ} (hN : 4 ≤ N) :
    Nat.sqrt (factorialExec (N + 1)) < factorialExec N := by
  apply Nat.sqrt_lt.mpr
  change (N + 1) * factorialExec N < factorialExec N * factorialExec N
  have h1 : N + 1 < factorialExec N := add_one_lt_factorialExec hN
  have hpos : 0 < factorialExec N := (factorialExec_pos_and_dvd N).1
  nlinarith

/-- **`A.6` Unconditional `4·A(E) ≤ E` Fit (`N ≥ 5`):** `4·N! ≤ ((N - 1)!)^2`. -/
theorem stepOMC_four_mul_le_sq {N : ℕ} (hN : 5 ≤ N) :
    4 * factorialExec N ≤ (factorialExec (N - 1)) ^ 2 := by
  have hbound : 4 * N ≤ factorialExec (N - 1) := by
    induction N, hN using Nat.le_induction with
    | base => norm_num [factorialExec]
    | succ k hk ih =>
      have hk1 : k + 1 - 1 = k := Nat.add_sub_cancel k 1
      have hkm : k - 1 + 1 = k := Nat.sub_add_cancel (by lia)
      have hstep : factorialExec k = k * factorialExec (k - 1) := by rw [← hkm]; rfl
      rw [hk1, hstep]
      nlinarith
  have hsub : N - 1 + 1 = N := Nat.sub_add_cancel (by lia)
  have hfact : factorialExec N = N * factorialExec (N - 1) := by rw [← hsub]; rfl
  rw [hfact, pow_two]
  nlinarith

/-- **`A.6` Unconditional `6·A(E) ≤ E` Fit (`N ≥ 6`):** `6·N! ≤ ((N - 1)!)^2`. -/
theorem stepOMC_six_mul_le_sq {N : ℕ} (hN : 6 ≤ N) :
    6 * factorialExec N ≤ (factorialExec (N - 1)) ^ 2 := by
  have hbound : 6 * N ≤ factorialExec (N - 1) := by
    induction N, hN using Nat.le_induction with
    | base => norm_num [factorialExec]
    | succ k hk ih =>
      have hk1 : k + 1 - 1 = k := Nat.add_sub_cancel k 1
      have hkm : k - 1 + 1 = k := Nat.sub_add_cancel (by lia)
      have hstep : factorialExec k = k * factorialExec (k - 1) := by rw [← hkm]; rfl
      rw [hk1, hstep]
      nlinarith
  have hsub : N - 1 + 1 = N := Nat.sub_add_cancel (by lia)
  have hfact : factorialExec N = N * factorialExec (N - 1) := by rw [← hsub]; rfl
  rw [hfact, pow_two]
  nlinarith

-- ============================================================================
-- Section 2: `A.5` Pure `PA-PA` 6-Cardinality Conservation, Disjoint LPF & `χ₄`
-- ============================================================================

/-- Lower `P-A` primes inside `W_win`. -/
def omcLowerPrimes (W_win : Finset ℕ) : Finset ℕ :=
  W_win.filter Nat.Prime

/-- Slots in `W_win` whose upper reflection `E - a` is `P-A` prime. -/
def omcUpperPrimes (E : ℕ) (W_win : Finset ℕ) : Finset ℕ :=
  W_win.filter (fun a => Nat.Prime (E - a))

/-- Strictly pure `PA-PA` Goldbach witness set inside `W_win`. -/
def omcWitnessPA (E : ℕ) (W_win : Finset ℕ) : Finset ℕ :=
  W_win.filter (fun a => Nat.Prime a ∧ Nat.Prime (E - a))

/-- Lower-prime / upper-composite miss set `A_miss(E)` inside `W_win`. -/
def omcMissSet (E : ℕ) (W_win : Finset ℕ) : Finset ℕ :=
  W_win.filter (fun a => Nat.Prime a ∧ ¬ Nat.Prime (E - a))

/-- Double-composite `CC` set inside `W_win`. -/
def omcCCSet (E : ℕ) (W_win : Finset ℕ) : Finset ℕ :=
  W_win.filter (fun a => ¬ Nat.Prime a ∧ ¬ Nat.Prime (E - a))

/-- **`A.5` Exact 6-Cardinality Conservation Laws:**
    1. `|𝒫_low| = W(E) + |A_miss|`,
    2. `W(E) + |W_win| = |𝒫_low| + |𝒫_up| + |CC|`. -/
theorem omc_six_cardinality_conservation (E : ℕ) (W_win : Finset ℕ) :
    (omcLowerPrimes W_win).card = (omcWitnessPA E W_win).card + (omcMissSet E W_win).card ∧
    (omcWitnessPA E W_win).card + W_win.card =
      (omcLowerPrimes W_win).card + (omcUpperPrimes E W_win).card + (omcCCSet E W_win).card := by
  have h1 : (omcLowerPrimes W_win).card = (omcWitnessPA E W_win).card + (omcMissSet E W_win).card := by
    have hsplit := card_filter_add_not (omcLowerPrimes W_win) (fun a => Nat.Prime (E - a))
    have hA : (omcLowerPrimes W_win).filter (fun a => Nat.Prime (E - a)) = omcWitnessPA E W_win := by
      ext a; simp [omcLowerPrimes, omcWitnessPA, and_assoc]
    have hB : (omcLowerPrimes W_win).filter (fun a => ¬ Nat.Prime (E - a)) = omcMissSet E W_win := by
      ext a; simp [omcLowerPrimes, omcMissSet, and_assoc]
    rw [hA, hB] at hsplit; exact hsplit.symm
  have h2 : (W_win.filter (fun a => ¬ Nat.Prime a)).card =
      (W_win.filter (fun a => ¬ Nat.Prime a ∧ Nat.Prime (E - a))).card + (omcCCSet E W_win).card := by
    have hsplit := card_filter_add_not (W_win.filter (fun a => ¬ Nat.Prime a)) (fun a => Nat.Prime (E - a))
    have hA : (W_win.filter (fun a => ¬ Nat.Prime a)).filter (fun a => Nat.Prime (E - a)) =
        W_win.filter (fun a => ¬ Nat.Prime a ∧ Nat.Prime (E - a)) := by ext a; simp [and_assoc]
    have hB : (W_win.filter (fun a => ¬ Nat.Prime a)).filter (fun a => ¬ Nat.Prime (E - a)) =
        omcCCSet E W_win := by ext a; simp [omcCCSet, and_assoc]
    rw [hA, hB] at hsplit; exact hsplit.symm
  have h3 : (omcUpperPrimes E W_win).card =
      (omcWitnessPA E W_win).card + (W_win.filter (fun a => ¬ Nat.Prime a ∧ Nat.Prime (E - a))).card := by
    have hsplit := card_filter_add_not (omcUpperPrimes E W_win) (fun a => Nat.Prime a)
    have hA : (omcUpperPrimes E W_win).filter (fun a => Nat.Prime a) = omcWitnessPA E W_win := by
      ext a; simp only [omcUpperPrimes, omcWitnessPA, Finset.mem_filter]; tauto
    have hB : (omcUpperPrimes E W_win).filter (fun a => ¬ Nat.Prime a) =
        W_win.filter (fun a => ¬ Nat.Prime a ∧ Nat.Prime (E - a)) := by
      ext a; simp only [omcUpperPrimes, Finset.mem_filter]; tauto
    rw [hA, hB] at hsplit; exact hsplit.symm
  have htot := card_filter_add_not W_win Nat.Prime
  change (omcLowerPrimes W_win).card + (W_win.filter (fun a => ¬ Nat.Prime a)).card = W_win.card at htot
  exact ⟨h1, by lia⟩

/-- Disjoint LPF first-ownership slice `H_q^{LPF}(𝒫_low)` inside `A_miss(E)` (`#067`). -/
def lpfOwnerSlice (E : ℕ) (W_win : Finset ℕ) (q : ℕ) : Finset ℕ :=
  (omcMissSet E W_win).filter (fun a => (E - a).minFac = q)

/-- **`#067` Disjoint LPF First-Ownership Partition (Zero Double-Counting):**
    Every upper composite `E - a` (`a ∈ A_miss`) has strictly ONE least prime factor
    `q = (E - a).minFac ≤ √E`, so the owner slices `H_q^{LPF}` are pairwise disjoint and
    sum identically to `|A_miss|`, yielding `W(E) + ∑_q |H_q^{LPF}| = |𝒫_low|`. -/
theorem disjoint_lpf_owner_partition {E : ℕ} {W_win : Finset ℕ}
    (hwin : ∀ a ∈ W_win, a + 2 ≤ E) :
    let Q := (Finset.Icc 2 (Nat.sqrt E)).filter Nat.Prime
    (Q : Set ℕ).PairwiseDisjoint (lpfOwnerSlice E W_win) ∧
    (∑ q ∈ Q, (lpfOwnerSlice E W_win q).card) = (omcMissSet E W_win).card ∧
    (omcWitnessPA E W_win).card + (∑ q ∈ Q, (lpfOwnerSlice E W_win q).card) =
      (omcLowerPrimes W_win).card := by
  intro Q
  have hdisj : (Q : Set ℕ).PairwiseDisjoint (lpfOwnerSlice E W_win) := by
    intro q₁ _ q₂ _ hne
    apply Finset.disjoint_left.mpr
    intro a h1 h2
    exact hne (((Finset.mem_filter.mp h1).2).symm.trans (Finset.mem_filter.mp h2).2)
  have hbi : Q.biUnion (lpfOwnerSlice E W_win) = omcMissSet E W_win := by
    ext a
    simp only [Finset.mem_biUnion, lpfOwnerSlice, Finset.mem_filter]
    constructor
    · rintro ⟨_, _, ha_m, _⟩; exact ha_m
    · intro ha_m
      have ha_w : a ∈ W_win := (Finset.mem_filter.mp ha_m).1
      have hnp : ¬ Nat.Prime (E - a) := (Finset.mem_filter.mp ha_m).2.2
      have hu2 : 2 ≤ E - a := by have := hwin a ha_w; lia
      let q := (E - a).minFac
      have hq_pr : Nat.Prime q := Nat.minFac_prime (by lia)
      have hq_sq : q * q ≤ E - a := by
        simpa [pow_two] using Nat.minFac_sq_le_self (by lia) hnp
      have hq_le : q ≤ Nat.sqrt E := Nat.le_sqrt.mpr (le_trans hq_sq (Nat.sub_le E a))
      exact ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hq_pr.two_le, hq_le⟩, hq_pr⟩, ha_m, rfl⟩
  have hsum : (∑ q ∈ Q, (lpfOwnerSlice E W_win q).card) = (omcMissSet E W_win).card := by
    rw [← Finset.card_biUnion hdisj, hbi]
  have hcons := (omc_six_cardinality_conservation E W_win).1
  exact ⟨hdisj, hsum, by lia⟩

/-- Chiral Mod-4 Catalan sign `χ₄(x) ∈ {-1, 0, +1}` (never canceled against `χ₄(E - x)`). -/
def chi4Sign (x : ℕ) : ℤ :=
  if x % 4 = 1 then 1 else if x % 4 = 3 then -1 else 0

/-- Chiral signed `PA-PA` witness sum `∑_{a ∈ W_pa} χ₄(a)` (`A.5`). -/
def omcChiralSignedCount (E : ℕ) (W_win : Finset ℕ) : ℤ :=
  ∑ a ∈ omcWitnessPA E W_win, chi4Sign a

/-- Exact Mod-4 chiral split of odd `PA-PA` witnesses into `R1_4` (`+1`) and `R3_4` (`-1`). -/
theorem omc_chiral_mod4_split {E : ℕ} {W_win : Finset ℕ}
    (hodd : ∀ a ∈ W_win, a % 2 = 1) :
    let W1 := (omcWitnessPA E W_win).filter (fun a => a % 4 = 1)
    let W3 := (omcWitnessPA E W_win).filter (fun a => a % 4 = 3)
    W1.card + W3.card = (omcWitnessPA E W_win).card ∧
    omcChiralSignedCount E W_win = (W1.card : ℤ) - (W3.card : ℤ) := by
  intro W1 W3
  have hodd_cases : ∀ a ∈ omcWitnessPA E W_win, a % 4 = 1 ∨ a % 4 = 3 := by
    intro a ha
    have ho : a % 2 = 1 := hodd a (Finset.mem_filter.mp ha).1
    have h4 : a % 4 < 4 := Nat.mod_lt a (by norm_num)
    have h2 : (a % 4) % 2 = 1 := by
      rw [Nat.mod_mod_of_dvd a (show 2 ∣ 4 from ⟨2, rfl⟩)]; exact ho
    generalize hr : a % 4 = r at h4 h2
    interval_cases r <;> simp_all
  have hW3_eq : W3 = (omcWitnessPA E W_win).filter (fun a => a % 4 ≠ 1) := by
    ext a
    simp only [W3, Finset.mem_filter]
    constructor
    · rintro ⟨ha, h3⟩; exact ⟨ha, by lia⟩
    · rintro ⟨ha, hne1⟩
      rcases hodd_cases a ha with h1 | h3
      · exact False.elim (hne1 h1)
      · exact ⟨ha, h3⟩
  have hcard : W1.card + W3.card = (omcWitnessPA E W_win).card := by
    rw [hW3_eq]
    exact card_filter_add_not (omcWitnessPA E W_win) (fun a => a % 4 = 1)
  have hsum : omcChiralSignedCount E W_win = (W1.card : ℤ) - (W3.card : ℤ) := by
    unfold omcChiralSignedCount
    have hdisj : Disjoint W1 W3 := by
      apply Finset.disjoint_left.mpr
      intro a h1 h3
      have := (Finset.mem_filter.mp h1).2
      have := (Finset.mem_filter.mp h3).2
      lia
    have hunion : W1 ∪ W3 = omcWitnessPA E W_win := by
      ext a
      simp only [W1, W3, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨ha, _⟩ | ⟨ha, _⟩) <;> exact ha
      · intro ha; rcases hodd_cases a ha with h1 | h3
        · exact Or.inl ⟨ha, h1⟩
        · exact Or.inr ⟨ha, h3⟩
    rw [← hunion, Finset.sum_union hdisj]
    have hs1 : ∑ a ∈ W1, chi4Sign a = (W1.card : ℤ) := by
      have : ∀ a ∈ W1, chi4Sign a = 1 := fun a ha => by
        simp [chi4Sign, (Finset.mem_filter.mp ha).2]
      rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hs3 : ∑ a ∈ W3, chi4Sign a = -(W3.card : ℤ) := by
      have : ∀ a ∈ W3, chi4Sign a = -1 := fun a ha => by
        simp [chi4Sign, (Finset.mem_filter.mp ha).2]
      rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, mul_neg_one]
    rw [hs1, hs3]; ring
  exact ⟨hcard, hsum⟩

-- ============================================================================
-- Section 3: `A.7` One-Arm Ratchet Repeating Middle (Midpoint + Extremis)
-- ============================================================================

/-- Group 2 (`F` — stepping forward lower arm) slot coordinate `3 + 2(s + j)`. -/
def ratchetForwardLower (s j : ℕ) : ℕ := 3 + 2 * (s + j)

/-- Group 1 (`R` — pinned backward upper arm) slot coordinate `(H - 1) - 2j`. -/
def ratchetPinnedUpper (H j : ℕ) : ℕ := H - 1 - 2 * j

/-- Extremis Reverse-Step Transpose lower coordinate `3 + 2j` (lower pinned). -/
def extremisReverseLower (j : ℕ) : ℕ := 3 + 2 * j

/-- Extremis Reverse-Step Transpose upper coordinate `(H - 3) - 2(s + j)` (upper steps inward). -/
def extremisReverseUpper (H s j : ℕ) : ℕ := H - 3 - 2 * (s + j)

theorem ratchet_forward_sum_eq {H s j : ℕ} (hbound : 2 * j + 1 ≤ H) :
    ratchetForwardLower s j + ratchetPinnedUpper H j = H + 2 + 2 * s := by
  unfold ratchetForwardLower ratchetPinnedUpper; lia

/-- **`A.7` Exact Reset Replay Identity (`R_new[k + j] = R_old[j]`):**
    On reset `H ↦ H + 2k`, Group 1 simply prepends `k` new slots and shifts every old bit down by `k`. -/
theorem ratchet_reset_replay_identity (H k j : ℕ) :
    ratchetPinnedUpper (H + 2 * k) (k + j) = ratchetPinnedUpper H j := by
  unfold ratchetPinnedUpper; lia

/-- **`A.7 §1` Midpoint Repeating Middle Core Overlap & `+Δ/2` Growth:**
    For `C(H) = [H/4, 3H/4]` with `4 ∣ H`, `4 ∣ Δ`, `Δ ≤ 2H`, the overlap with `C(H + Δ)` is
    `[(H + Δ)/4, 3H/4]` while the core width strictly grows by `+Δ/2`. -/
theorem midpoint_repeating_middle_overlap_and_growth {H Δ : ℕ}
    (h4H : 4 ∣ H) (h4D : 4 ∣ Δ) (hD : Δ ≤ 2 * H) :
    (H + Δ) / 4 ≤ 3 * H / 4 ∧
    (3 * H / 4 - (H + Δ) / 4) = H / 2 - Δ / 4 ∧
    (3 * (H + Δ) / 4 - (H + Δ) / 4) = (3 * H / 4 - H / 4) + Δ / 2 := by
  rcases h4H with ⟨h, rfl⟩
  rcases h4D with ⟨d, rfl⟩
  have h1 : (4 * h + 4 * d) / 4 = h + d := by
    rw [show 4 * h + 4 * d = 4 * (h + d) by ring, Nat.mul_div_right _ (by norm_num)]
  have h2 : 3 * (4 * h) / 4 = 3 * h := by
    rw [show 3 * (4 * h) = 4 * (3 * h) by ring, Nat.mul_div_right _ (by norm_num)]
  have h3 : 3 * (4 * h + 4 * d) / 4 = 3 * (h + d) := by
    rw [show 3 * (4 * h + 4 * d) = 4 * (3 * (h + d)) by ring, Nat.mul_div_right _ (by norm_num)]
  have h4 : 4 * h / 2 = 2 * h := by
    rw [show 4 * h = 2 * (2 * h) by ring, Nat.mul_div_right _ (by norm_num)]
  have h5 : 4 * d / 4 = d := Nat.mul_div_right d (by norm_num)
  have h6 : 4 * h / 4 = h := Nat.mul_div_right h (by norm_num)
  have h7 : 4 * d / 2 = 2 * d := by
    rw [show 4 * d = 2 * (2 * d) by ring, Nat.mul_div_right _ (by norm_num)]
  rw [h1, h2, h3, h4, h5, h6, h7]
  exact ⟨by lia, by lia, by lia⟩

/-- **`A.7 §2` Pure `ℕ`-Safe Extremis Reverse-Step Transpose (`E = H - 2s`, zero underflow):** -/
theorem extremis_reverse_step_transpose_sum {H s j : ℕ} (hbound : 2 * (s + j) + 3 ≤ H) :
    extremisReverseLower j + extremisReverseUpper H s j = H - 2 * s := by
  unfold extremisReverseLower extremisReverseUpper; lia

/-- **`A.7 §2` Outside-In Extremis Repeating Middle Maps 100% Into Surviving Upper Overlap:**
    Across the full cycle `E ∈ [H + 2, H + Δ]`, every `a ∈ [Δ, W_ext - Δ)` reflects strictly
    into `(H - W_ext + Δ, H]` — zero newly appended `Δ`-cap bits and zero outer `[3, Δ)` primes. -/
theorem extremis_repeating_middle_in_surviving_overlap {H W_ext Δ E a : ℕ}
    (hW : W_ext ≤ H) (hE_lo : H + 2 ≤ E) (hE_hi : E ≤ H + Δ)
    (ha_lo : Δ ≤ a) (ha_hi : a + Δ < W_ext) :
    H - W_ext + Δ < E - a ∧ E - a ≤ H := by
  exact ⟨by lia, by lia⟩

-- ============================================================================
-- Section 4: `A.9` Mirrored OMC Void-Cardinality Polynomial & `#128` Linear Collapse
-- ============================================================================

/-- Upper-mirror proper-shadow multiplicity `m_E^+(p)` across primes `q ≤ √E` (`A.9`). -/
def properUpperShadowMult (E a : ℕ) : ℕ :=
  ((Finset.Icc 2 (Nat.sqrt E)).filter (fun q => Nat.Prime q ∧ q * q ≤ E - a ∧ q ∣ (E - a))).card

/-- Constant coefficient `[u^0] F_{P_E}^{OMC}(u, 1, 1; 1)` counting `P-A` primes with `m_E^+(p) = 0`. -/
def voidPolyConstCoeff (E : ℕ) (W_win : Finset ℕ) : ℕ :=
  ((omcLowerPrimes W_win).filter (fun p => properUpperShadowMult E p = 0)).card

/-- **`A.9` Exact `[u^0] F_{P_E}^{OMC} = W(E)` Identity:** -/
theorem voidPolyConstCoeff_eq_pa_pa {E : ℕ} {W_win : Finset ℕ}
    (hwin : ∀ a ∈ W_win, a + 2 ≤ E) :
    voidPolyConstCoeff E W_win = (omcWitnessPA E W_win).card := by
  unfold voidPolyConstCoeff
  congr 1
  ext p
  simp only [omcLowerPrimes, omcWitnessPA, Finset.mem_filter]
  constructor
  · rintro ⟨⟨hpw, hp_pr⟩, hm0⟩
    refine ⟨hpw, hp_pr, ?_⟩
    by_contra hnp
    have hu2 : 2 ≤ E - p := by have := hwin p hpw; lia
    let q := (E - p).minFac
    have hq_pr : Nat.Prime q := Nat.minFac_prime (by lia)
    have hq_dvd : q ∣ E - p := Nat.minFac_dvd (E - p)
    have hq_sq : q * q ≤ E - p := by
      simpa [pow_two] using Nat.minFac_sq_le_self (by lia) hnp
    have hq_le : q ≤ Nat.sqrt E := Nat.le_sqrt.mpr (le_trans hq_sq (Nat.sub_le E p))
    have hmem : q ∈ (Finset.Icc 2 (Nat.sqrt E)).filter
        (fun r => Nat.Prime r ∧ r * r ≤ E - p ∧ r ∣ (E - p)) :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hq_pr.two_le, hq_le⟩, hq_pr, hq_sq, hq_dvd⟩
    have hpos : 0 < properUpperShadowMult E p := Finset.card_pos.mpr ⟨q, hmem⟩
    lia
  · rintro ⟨hpw, hp_pr, hu_pr⟩
    refine ⟨⟨hpw, hp_pr⟩, ?_⟩
    unfold properUpperShadowMult
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro q hq
    obtain ⟨_, hq_pr, hq_sq, hq_dvd⟩ := Finset.mem_filter.mp hq
    have heq := (Nat.prime_dvd_prime_iff_eq hq_pr hu_pr).mp hq_dvd
    have hq2 : 2 ≤ q := hq_pr.two_le
    rw [heq] at hq_sq hq2
    nlinarith

/-- **`A.9` / `#128` Square-Shell Linear Collapse Lifted to OMC:**
    When every reflected upper value `E - p` (`p ∈ T`) lies in a cube-root-screened square shell
    `[S^2 + 1, (S+1)^2 - 1]` (`(S+1)^2 < (z+1)^3`, no prime `r ≤ z` divides `E - p`), every
    composite `E - p` has strictly ONE prime divisor `q ∈ (z, S]` (zero two-channel collisions),
    giving the exact linear identity `|W_T| + ∑_{z < q ≤ S} |H_q(T)| = |T|`. -/
theorem square_shell_linear_collapse {E S z : ℕ} {T : Finset ℕ}
    (hS : 1 ≤ S)
    (hCube : (S + 1) * (S + 1) < (z + 1) * (z + 1) * (z + 1))
    (hT : ∀ p ∈ T, p ≤ E ∧ S * S + 1 ≤ E - p ∧ E - p < (S + 1) * (S + 1) ∧
      ∀ r : ℕ, Nat.Prime r → r ≤ z → ¬ (r ∣ (E - p))) :
    let Q := (Finset.Ioc z S).filter Nat.Prime
    (Q : Set ℕ).PairwiseDisjoint (fun q => T.filter (fun p => q ∣ (E - p))) ∧
    (T.filter (fun p => Nat.Prime (E - p))).card +
      (∑ q ∈ Q, (T.filter (fun p => q ∣ (E - p))).card) = T.card := by
  intro Q
  have hdisj : (Q : Set ℕ).PairwiseDisjoint (fun q => T.filter (fun p => q ∣ (E - p))) := by
    intro q₁ hq₁ q₂ hq₂ hne
    apply Finset.disjoint_left.mpr
    intro p hp1 hp2
    have hq1_pr : Nat.Prime q₁ := (Finset.mem_filter.mp hq₁).2
    have hq2_pr : Nat.Prime q₂ := (Finset.mem_filter.mp hq₂).2
    have hq1_gt : z < q₁ := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq₁).1).1
    have hq2_gt : z < q₂ := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq₂).1).1
    have hq1_le : q₁ ≤ S := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq₁).1).2
    have hq2_le : q₂ ≤ S := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq₂).1).2
    have hpT : p ∈ T := (Finset.mem_filter.mp hp1).1
    have hd1 : q₁ ∣ E - p := (Finset.mem_filter.mp hp1).2
    have hd2 : q₂ ∣ E - p := (Finset.mem_filter.mp hp2).2
    have hcop : Nat.Coprime q₁ q₂ := (Nat.coprime_primes hq1_pr hq2_pr).mpr hne
    rcases hcop.mul_dvd_of_dvd_of_dvd hd1 hd2 with ⟨m, hm⟩
    have hinfo := hT p hpT
    have hu_pos : 0 < E - p := by nlinarith [hinfo.2.1]
    have hm_ne0 : m ≠ 0 := fun h0 => by rw [h0, mul_zero] at hm; lia
    have hm_ne1 : m ≠ 1 := fun hm1 => by
      rw [hm1, mul_one] at hm
      have hle : q₁ * q₂ ≤ S * S := Nat.mul_le_mul hq1_le hq2_le
      lia
    have hm2 : 2 ≤ m := by lia
    let r := m.minFac
    have hr_pr : Nat.Prime r := Nat.minFac_prime (by lia)
    have hr_dvd_u : r ∣ E - p := hm ▸ dvd_mul_of_dvd_right (Nat.minFac_dvd m) (q₁ * q₂)
    have hr_gt : z < r := by
      by_contra hle
      exact hinfo.2.2.2 r hr_pr (Nat.le_of_not_gt hle) hr_dvd_u
    have hge_cube : (z + 1) * (z + 1) * (z + 1) ≤ E - p := by
      rw [hm]
      have h12 : (z + 1) * (z + 1) ≤ q₁ * q₂ := Nat.mul_le_mul hq1_gt hq2_gt
      have h3 : z + 1 ≤ m := le_trans hr_gt (Nat.minFac_le (by lia))
      exact Nat.mul_le_mul h12 h3
    lia
  have hbi : Q.biUnion (fun q => T.filter (fun p => q ∣ (E - p))) =
      T.filter (fun p => ¬ Nat.Prime (E - p)) := by
    ext p
    simp only [Finset.mem_biUnion, Finset.mem_filter]
    constructor
    · rintro ⟨q, hqQ, hpT, hdvd⟩
      have hq_pr : Nat.Prime q := (Finset.mem_filter.mp hqQ).2
      have hq_le : q ≤ S := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hqQ).1).2
      have hinfo := hT p hpT
      refine ⟨hpT, fun hu_pr => ?_⟩
      have heq := (Nat.prime_dvd_prime_iff_eq hq_pr hu_pr).mp hdvd
      have hle : q ≤ S * S := le_trans hq_le (Nat.le_mul_self S)
      lia
    · rintro ⟨hpT, hnp⟩
      have hinfo := hT p hpT
      have hu2 : 2 ≤ E - p := by nlinarith [hinfo.2.1]
      let q := (E - p).minFac
      have hq_pr : Nat.Prime q := Nat.minFac_prime (by lia)
      have hq_dvd : q ∣ E - p := Nat.minFac_dvd (E - p)
      have hq_sq : q * q ≤ E - p := by
        simpa [pow_two] using Nat.minFac_sq_le_self (by lia) hnp
      have hq_le : q ≤ S := by
        by_contra hgt
        have hge : S + 1 ≤ q := Nat.succ_le_of_lt (Nat.lt_of_not_ge hgt)
        have hsq : (S + 1) * (S + 1) ≤ q * q := Nat.mul_le_mul hge hge
        lia
      have hq_gt : z < q := by
        by_contra hle
        exact hinfo.2.2.2 q hq_pr (Nat.le_of_not_gt hle) hq_dvd
      exact ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hq_gt, hq_le⟩, hq_pr⟩, hpT, hq_dvd⟩
  have hsum : (∑ q ∈ Q, (T.filter (fun p => q ∣ (E - p))).card) =
      (T.filter (fun p => ¬ Nat.Prime (E - p))).card := by
    rw [← Finset.card_biUnion hdisj, hbi]
  have hsplit := card_filter_add_not T (fun p => Nat.Prime (E - p))
  exact ⟨hdisj, by lia⟩

-- ============================================================================
-- Section 5: Exact Coset-Step Base Anchors, 3-Way Survival Equivalence & Capstone
-- ============================================================================

/-- Exact Factorial Coset Anchor `(6!)^2 = 518,400` unconditionally certified. -/
theorem goldbach_through_fact6_sq :
    ∀ E : ℕ, 4 ≤ E → E < (factorialExec 6) ^ 2 → 2 ∣ E → HasGoldbachPair E := by
  intro E h4 hlt hEven
  have hval : (factorialExec 6) ^ 2 = 518400 := by norm_num [factorialExec]
  exact goldbach_prefix_through_223093290 E h4 (by lia) hEven

/-- Exact Factorial Coset Anchor `(7!)^2 = 25,401,600` unconditionally certified. -/
theorem goldbach_through_fact7_sq :
    ∀ E : ℕ, 4 ≤ E → E < (factorialExec 7) ^ 2 → 2 ∣ E → HasGoldbachPair E := by
  intro E h4 hlt hEven
  have hval : (factorialExec 7) ^ 2 = 25401600 := by norm_num [factorialExec]
  exact goldbach_prefix_through_223093290 E h4 (by lia) hEven

/-- Exact Primorial Coset Anchor `23# = 223,092,870` unconditionally certified. -/
theorem goldbach_through_primorial23 :
    ∀ E : ℕ, 4 ≤ E → E ≤ primorialUpTo 23 → 2 ∣ E → HasGoldbachPair E := by
  intro E h4 hle hEven
  have hval : primorialUpTo 23 = 223092870 := rfl
  exact goldbach_prefix_through_223093290 E h4 (by lia) hEven

/-- **Jesse's Exact 3-Way Survival Equivalence (`A.5` + `A.7` + `A.9`):**
    On any lower window `W_win ⊆ [3, E/2]` for even `E ≥ 6`:
    1. Pure `PA-PA` witness survival (`(omcWitnessPA E W_win).Nonempty`),
    2. Disjoint LPF first-ownership survival (`∑_q |H_q^{LPF}| < |𝒫_low|`),
    3. Void-Cardinality constant-coefficient positivity (`1 ≤ [u^0] F_{P_E}^{OMC}`),
    are identically equivalent and certify `HasGoldbachPair E`. -/
theorem jesse_three_way_survival_equivalence {E : ℕ} {W_win : Finset ℕ}
    (hE6 : 6 ≤ E) (hwin : W_win ⊆ Finset.Icc 3 (E / 2)) :
    let Q := (Finset.Icc 2 (Nat.sqrt E)).filter Nat.Prime
    ((omcWitnessPA E W_win).Nonempty ↔
      (∑ q ∈ Q, (lpfOwnerSlice E W_win q).card) < (omcLowerPrimes W_win).card) ∧
    ((omcWitnessPA E W_win).Nonempty ↔ 1 ≤ voidPolyConstCoeff E W_win) ∧
    ((omcWitnessPA E W_win).Nonempty → HasGoldbachPair E) := by
  intro Q
  have hwin2 : ∀ a ∈ W_win, a + 2 ≤ E := by
    intro a ha
    have hIcc := Finset.mem_Icc.mp (hwin ha)
    have h2 : 2 * (E / 2) ≤ E := Nat.mul_div_le E 2
    lia
  have hpart := (disjoint_lpf_owner_partition hwin2).2.2
  have hvoid := voidPolyConstCoeff_eq_pa_pa hwin2
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · intro hne
      have hpos : 0 < (omcWitnessPA E W_win).card := Finset.card_pos.mpr hne
      lia
    · intro hlt
      exact Finset.card_pos.mp (by lia)
  · rw [hvoid, ← Finset.card_pos]
    exact ⟨fun h => h, fun h => h⟩
  · rintro ⟨a, ha⟩
    obtain ⟨haw, hp1, hp2⟩ := Finset.mem_filter.mp ha
    obtain ⟨h3, hM⟩ := Finset.mem_Icc.mp (hwin haw)
    exact ⟨a, by lia, hM, hp1, hp2⟩

/-- **Jesse's Hanging Lemma (Stepping Survival Hypothesis, Anchored at Factorial Coset `(N₀!)^2`):** -/
def FactorialCosetSteppingSurvivalGate (N₀ : ℕ) : Prop :=
  ∀ E : ℕ, (factorialExec N₀) ^ 2 ≤ E → 2 ∣ E →
    ∃ W_win : Finset ℕ, W_win ⊆ Finset.Icc 3 (E / 2) ∧ (omcWitnessPA E W_win).Nonempty

/-- **One-Arm Ratchet Repeating-Middle Specialization (`A.7`):** -/
def RepeatingMiddleRatchetSurvivalGate (N₀ : ℕ) : Prop :=
  ∀ E : ℕ, (factorialExec N₀) ^ 2 ≤ E → 2 ∣ E →
    ∃ H s j : ℕ,
      2 * j + 1 ≤ H ∧
      E = H + 2 + 2 * s ∧
      ratchetForwardLower s j ≤ E / 2 ∧
      Nat.Prime (ratchetForwardLower s j) ∧
      Nat.Prime (ratchetPinnedUpper H j)

theorem factorialCosetStepping_of_repeatingMiddleRatchet {N₀ : ℕ}
    (hR : RepeatingMiddleRatchetSurvivalGate N₀) :
    FactorialCosetSteppingSurvivalGate N₀ := by
  intro E hE hEven
  obtain ⟨H, s, j, hb, hEq, hle, hpL, hpU⟩ := hR E hE hEven
  have hsum := ratchet_forward_sum_eq (s := s) hb
  have hU_eq : E - ratchetForwardLower s j = ratchetPinnedUpper H j := by lia
  refine ⟨{ratchetForwardLower s j}, ?_, ⟨ratchetForwardLower s j, ?_⟩⟩
  · intro a ha
    rw [Finset.mem_singleton.mp ha]
    exact Finset.mem_Icc.mpr ⟨by unfold ratchetForwardLower; lia, hle⟩
  · rw [omcWitnessPA, Finset.mem_filter]
    exact ⟨Finset.mem_singleton_self _, hpL, hU_eq ▸ hpU⟩

/-- **Factorial-Coset Capstone (Anchored at `(7!)^2 = 25,401,600`):** -/
theorem binary_goldbach_of_factorial_coset_stepping_above_fact7_sq
    (h_step : FactorialCosetSteppingSurvivalGate 7) :
    ∀ E : ℕ, 4 ≤ E → 2 ∣ E → HasGoldbachPair E := by
  intro E h4 hEven
  rcases lt_or_ge E ((factorialExec 7) ^ 2) with hlt | hge
  · exact goldbach_through_fact7_sq E h4 hlt hEven
  · obtain ⟨W_win, hsub, hne⟩ := h_step E hge hEven
    have hE6 : 6 ≤ E := by
      have : (factorialExec 7) ^ 2 = 25401600 := by norm_num [factorialExec]
      lia
    exact (jesse_three_way_survival_equivalence hE6 hsub).2.2 hne

/-- **Factorial-Coset Capstone (Anchored at `(6!)^2 = 518,400`):** -/
theorem binary_goldbach_of_factorial_coset_stepping_above_fact6_sq
    (h_step : FactorialCosetSteppingSurvivalGate 6) :
    ∀ E : ℕ, 4 ≤ E → 2 ∣ E → HasGoldbachPair E := by
  intro E h4 hEven
  rcases lt_or_ge E ((factorialExec 6) ^ 2) with hlt | hge
  · exact goldbach_through_fact6_sq E h4 hlt hEven
  · obtain ⟨W_win, hsub, hne⟩ := h_step E hge hEven
    have hE6 : 6 ≤ E := by
      have : (factorialExec 6) ^ 2 = 518400 := by norm_num [factorialExec]
      lia
    exact (jesse_three_way_survival_equivalence hE6 hsub).2.2 hne

#print axioms depthPulseNat_eq_one_iff_dvd
#print axioms valSelectorNat_eq_one_iff
#print axioms waveSegmentPA_exact_prime_iff
#print axioms waveSegmentPA_clip_eq
#print axioms stepOMC_self_contained_promotion
#print axioms stepOMC_four_mul_le_sq
#print axioms stepOMC_six_mul_le_sq
#print axioms omc_six_cardinality_conservation
#print axioms disjoint_lpf_owner_partition
#print axioms omc_chiral_mod4_split
#print axioms ratchet_reset_replay_identity
#print axioms midpoint_repeating_middle_overlap_and_growth
#print axioms extremis_reverse_step_transpose_sum
#print axioms voidPolyConstCoeff_eq_pa_pa
#print axioms square_shell_linear_collapse
#print axioms jesse_three_way_survival_equivalence
#print axioms binary_goldbach_of_factorial_coset_stepping_above_fact7_sq
#print axioms binary_goldbach_of_factorial_coset_stepping_above_fact6_sq

end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.FactorialCosetOMCRatchet
