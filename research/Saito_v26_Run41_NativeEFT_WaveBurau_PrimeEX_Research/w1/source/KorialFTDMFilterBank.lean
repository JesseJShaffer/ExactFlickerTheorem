module

public import FTDM_Orthogonal_WaveModulator.OrthogonalFrequencyTDMmultiplexor
public import RiemannHypothesis.SingleSourceFlickerAndGaussBurau
public import LegendreClosure.Gate1WPhaseTemplates

set_option autoImplicit false

namespace ExactFlickerTheorem.LegendreClosure.KorialFTDMFilterBank

open scoped BigOperators
open ExactFlickerTheorem.RiemannHypothesis.SingleSourceFlickerAndGaussBurau

@[expose] public section

-- ============================================================================
-- SECTION 1: K-ORIALS, CENTERED FTDM CHANNELS & MULTI-HIT PARSEVAL ENERGY
-- ============================================================================

/-- Windowed rising factorial (K-orial): `K(a, L) = ∏_{j < L} (a + j)`. -/
def korial (a L : ℕ) : ℕ :=
  ∏ j ∈ Finset.range L, (a + j)

/-- Twin-centered 3-term K-orial around anchor `W`: `K_twin(W) = (W - 1) * W * (W + 1)`. -/
def korialTwinCenter (W : ℕ) : ℕ :=
  (W - 1) * W * (W + 1)

/-- Centered integer FTDM channel `wOrthZ q n = q * [q ∣ n] - 1` (aligned with `#053` `wOrth`). -/
abbrev wOrthZ (q n : ℕ) : ℤ :=
  FTDM_Orthogonal_WaveModulator.OrthogonalFrequencyTDMmultiplexor.wOrth q n 0

theorem wOrthZ_eq_ite_dvd (q n : ℕ) :
    wOrthZ q n = if q ∣ n then (q : ℤ) - 1 else -1 := by
  unfold wOrthZ FTDM_Orthogonal_WaveModulator.OrthogonalFrequencyTDMmultiplexor.wOrth
  simp only [Nat.zero_mod, ← Nat.dvd_iff_mod_eq_zero]

/-- Multi-hit count of `q`-divisible elements inside an arbitrary finite slice `R`. -/
def channelHitCount (R : Finset ℕ) (q : ℕ) : ℕ :=
  (R.filter (fun n => q ∣ n)).card

/-- Manifestly non-negative multi-hit Stage 5 rational Parseval energy (`LEG-GUARD-04`):
    `E_2(R, Q) = ∑_{q ∈ Q} (h_q(R) - |R| / q)^2 ≥ 0`. -/
def parsevalE2Q (R Q : Finset ℕ) : ℚ :=
  ∑ q ∈ Q, ((channelHitCount R q : ℚ) - (R.card : ℚ) / (q : ℚ)) ^ 2

-- ============================================================================
-- SECTION 2: K-ORIAL DIVISIBILITY, HALF-FACTORIAL SEAL & ZERO-CRT CORRIDOR
-- ============================================================================

private theorem korial_eq_descFactorial {a : ℕ} (ha : 1 ≤ a) (L : ℕ) :
    korial a L = (a + L - 1).descFactorial L := by
  induction L with
  | zero => simp [korial]
  | succ k ih =>
    unfold korial at ih ⊢
    rw [Finset.prod_range_succ, ih]
    have hsub : a + (k + 1) - 1 = (a + k - 1) + 1 := by
      have h1 : 1 ≤ a + k := by linarith
      rw [show a + (k + 1) - 1 = a + k by rw [← add_assoc, Nat.add_sub_cancel],
        Nat.sub_add_cancel h1]
    have htop : (a + k - 1) + 1 = a + k := Nat.sub_add_cancel (by linarith)
    rw [hsub, Nat.succ_descFactorial_succ, htop, mul_comm]

/-- **`#125.1` (Baseband Factorial Ownership):** `L! ∣ korial a L` for all `a, L : ℕ`. -/
theorem factorial_dvd_korial (a L : ℕ) :
    Nat.factorial L ∣ korial a L := by
  cases a with
  | zero =>
    cases L with
    | zero => simp [korial]
    | succ k =>
      have h0 : korial 0 (k + 1) = 0 := by
        unfold korial
        exact Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.succ_pos k)) (by simp)
      rw [h0]
      exact dvd_zero _
  | succ a' =>
    rw [korial_eq_descFactorial (Nat.succ_pos a') L, Nat.descFactorial_eq_factorial_mul_choose]
    exact dvd_mul_right _ _

/-- **`#125.2` (Direct Window Prime Capture):** Every `p ∈ [a, a + L)` divides `korial a L`. -/
theorem korial_captures_window_primes {a L p : ℕ} (hlo : a ≤ p) (hhi : p < a + L) :
    p ∣ korial a L := by
  unfold korial
  have hj : p - a ∈ Finset.range L := Finset.mem_range.mpr (by
    have := Nat.sub_add_cancel hlo; linarith)
  have hmem := Finset.dvd_prod_of_mem (fun j => a + j) hj
  rwa [add_comm, Nat.sub_add_cancel hlo] at hmem

/-- **`#125.3` (Half-Factorial Primorial Seal):**
    When `1 ≤ a ≤ (pTop + 1) / 2` and `pTop < a + L`, EVERY prime `p ≤ pTop` divides `korial a L`! -/
theorem korial_half_factorial_captures_all_primes {a L pTop p : ℕ}
    (_ha : 1 ≤ a) (ha_half : a ≤ (pTop + 1) / 2) (hhi : pTop < a + L)
    (hp : Nat.Prime p) (hp_le : p ≤ pTop) :
    p ∣ korial a L := by
  by_cases hap : a ≤ p
  · exact korial_captures_window_primes hap (lt_of_le_of_lt hp_le hhi)
  · have hlt : p < a := Nat.lt_of_not_ge hap
    have h2a : 2 * a ≤ pTop + 1 := by
      have hdm := Nat.div_add_mod (pTop + 1) 2
      have hm := Nat.mul_le_mul_left 2 ha_half
      linarith [Nat.zero_le ((pTop + 1) % 2)]
    have hpL : p ≤ L := by linarith
    exact dvd_trans (Nat.dvd_factorial hp.pos hpL) (factorial_dvd_korial a L)

/-- **`#125.4` (Twin-Centered Arbitrary-Anchor Zero-CRT Composite Corridor):**
    For `W ≥ 6`, `k : ℕ`, any modulus `R` divisible by every prime factor of `korialTwinCenter W`,
    anchor `X := k * R + W`, and offset `u : ℤ` with explicit positivity guard
    `(hpos : (0 : ℤ) < (X : ℤ) + u)` and `u.natAbs ≤ 1 ∨ 1 < Nat.gcd u.natAbs W`:
    `1 < Nat.gcd ((X : ℤ) + u).toNat R`. -/
theorem korial_twin_corridor_composite {W k R : ℕ} (hW : 6 ≤ W) (_hk : 1 ≤ k) (hR_pos : 1 ≤ R)
    (hR : ∀ p : ℕ, Nat.Prime p → p ∣ korialTwinCenter W → p ∣ R) (u : ℤ)
    (hpos : (0 : ℤ) < ((k * R + W : ℕ) : ℤ) + u)
    (hu : u.natAbs ≤ 1 ∨ 1 < Nat.gcd u.natAbs W) :
    1 < Nat.gcd (((k * R + W : ℕ) : ℤ) + u).toNat R := by
  have hW_ne1 : W ≠ 1 := by linarith
  have hpW : Nat.Prime W.minFac := Nat.minFac_prime hW_ne1
  have hpW_R : W.minFac ∣ R := hR W.minFac hpW (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Nat.minFac_dvd W) _) _)
  have hnn : (0 : ℤ) ≤ ((k * R + W : ℕ) : ℤ) + u := le_of_lt hpos
  set m : ℕ := (((k * R + W : ℕ) : ℤ) + u).toNat
  have hmZ : (m : ℤ) = ((k * R + W : ℕ) : ℤ) + u := Int.toNat_of_nonneg hnn
  have hprime_hit : ∀ p : ℕ, Nat.Prime p → p ∣ R → (p : ℤ) ∣ (m : ℤ) → 1 < Nat.gcd m R :=
    fun p hp hpR hpmZ => by
      have hpm : p ∣ m := Int.natCast_dvd_natCast.mp hpmZ
      exact lt_of_lt_of_le hp.one_lt (Nat.le_of_dvd (Nat.gcd_pos_of_pos_right m hR_pos) (Nat.dvd_gcd hpm hpR))
  rcases hu with hu1 | hg1
  · have hu_cases : u = 0 ∨ u = 1 ∨ u = -1 := by
      rcases Int.natAbs_eq u with heq | heq
      · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hu1 with h0 | h1
        · exact Or.inl (by rw [heq, h0]; rfl)
        · exact Or.inr (Or.inl (by rw [heq, h1]; rfl))
      · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hu1 with h0 | h1
        · exact Or.inl (by rw [heq, h0]; rfl)
        · exact Or.inr (Or.inr (by rw [heq, h1]; rfl))
    rcases hu_cases with rfl | rfl | rfl
    · refine hprime_hit W.minFac hpW hpW_R ?_
      rw [hmZ, add_zero]; push_cast
      exact dvd_add (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hpW_R) _)
        (Int.natCast_dvd_natCast.mpr (Nat.minFac_dvd W))
    · have hp1 : Nat.Prime (W + 1).minFac := Nat.minFac_prime (by linarith)
      have hp1_R : (W + 1).minFac ∣ R := hR _ hp1 (dvd_mul_of_dvd_right (Nat.minFac_dvd (W + 1)) _)
      refine hprime_hit (W + 1).minFac hp1 hp1_R ?_
      rw [hmZ]; push_cast
      rw [add_assoc, show (W : ℤ) + 1 = ((W + 1 : ℕ) : ℤ) by push_cast; rfl]
      exact dvd_add (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hp1_R) _)
        (Int.natCast_dvd_natCast.mpr (Nat.minFac_dvd (W + 1)))
    · have hWm : 2 ≤ W - 1 := by have := Nat.sub_add_cancel (by linarith : 1 ≤ W); linarith
      have hp_m : Nat.Prime (W - 1).minFac := Nat.minFac_prime (by linarith)
      have hp_mR : (W - 1).minFac ∣ R :=
        hR _ hp_m (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (Nat.minFac_dvd (W - 1)) _) _)
      refine hprime_hit (W - 1).minFac hp_m hp_mR ?_
      rw [hmZ]; push_cast
      have hWsub : ((W : ℤ) + -1) = ((W - 1 : ℕ) : ℤ) := by
        rw [Nat.cast_sub (by linarith : 1 ≤ W)]; push_cast; ring
      rw [add_assoc, hWsub]
      exact dvd_add (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hp_mR) _)
        (Int.natCast_dvd_natCast.mpr (Nat.minFac_dvd (W - 1)))
  · set g := Nat.gcd u.natAbs W
    have hp : Nat.Prime g.minFac := Nat.minFac_prime (by linarith)
    have hpg : g.minFac ∣ g := Nat.minFac_dvd g
    have hpW' : g.minFac ∣ W := dvd_trans hpg (Nat.gcd_dvd_right u.natAbs W)
    have hpuN : g.minFac ∣ u.natAbs := dvd_trans hpg (Nat.gcd_dvd_left u.natAbs W)
    have hpuZ : (g.minFac : ℤ) ∣ u := Int.natCast_dvd.mpr hpuN
    have hpR : g.minFac ∣ R := hR _ hp (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hpW' _) _)
    refine hprime_hit g.minFac hp hpR ?_
    rw [hmZ]; push_cast
    exact dvd_add (dvd_add (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hpR) _)
      (Int.natCast_dvd_natCast.mpr hpW')) hpuZ

/-- Companion corollary deriving the positivity guard `(0 : ℤ) < (k * R + W : ℤ) + u` from `1 ≤ k` and `u.natAbs ≤ R`. -/
theorem korial_twin_corridor_composite_of_natAbs_le {W k R : ℕ} (hW : 6 ≤ W) (hk : 1 ≤ k) (hR_pos : 1 ≤ R)
    (hR : ∀ p : ℕ, Nat.Prime p → p ∣ korialTwinCenter W → p ∣ R) (u : ℤ)
    (hu_le : u.natAbs ≤ R) (hu : u.natAbs ≤ 1 ∨ 1 < Nat.gcd u.natAbs W) :
    1 < Nat.gcd (((k * R + W : ℕ) : ℤ) + u).toNat R := by
  have hu_ge : -(R : ℤ) ≤ u := by
    have h1 : (u.natAbs : ℤ) ≤ (R : ℤ) := Int.ofNat_le.mpr hu_le
    rcases Int.natAbs_eq u with h | h <;> linarith [Int.natCast_nonneg u.natAbs]
  have hkR : (R : ℤ) ≤ (k : ℤ) * (R : ℤ) := by exact_mod_cast (by nlinarith : R ≤ k * R)
  have hW6 : (6 : ℤ) ≤ (W : ℤ) := by exact_mod_cast hW
  have hpos : (0 : ℤ) < ((k * R + W : ℕ) : ℤ) + u := by push_cast; linarith
  exact korial_twin_corridor_composite hW hk hR_pos hR u hpos hu

-- ============================================================================
-- SECTION 3: 4-BAND FTDM SPECTRAL PARTITION, DC-LOCK & AC ZERO-MEAN
-- ============================================================================

/-- **`#125.5` (Exact 4-Band FTDM Spectral Partition):**
    Every finite prime set `P_all` partitions disjointly into Baseband (`≤ L`), Sub-Harmonic/Window
    (`L < p < a + L` and `p ∣ korial a L`), Uncaptured Notch (`L < p < a` and `¬(p ∣ korial a L)`),
    and High (`a + L ≤ p`). -/
theorem korial_spectral_partition (P_all : Finset ℕ) {a : ℕ} (ha : 1 ≤ a) (L : ℕ) :
    let P_base  := P_all.filter (fun p => p ≤ L)
    let P_sub   := P_all.filter (fun p => L < p ∧ p < a + L ∧ p ∣ korial a L)
    let P_notch := P_all.filter (fun p => L < p ∧ p < a ∧ ¬ (p ∣ korial a L))
    let P_high  := P_all.filter (fun p => a + L ≤ p)
    P_all = P_base ∪ P_sub ∪ P_notch ∪ P_high ∧
    Disjoint P_base P_sub ∧ Disjoint P_base P_notch ∧ Disjoint P_base P_high ∧
    Disjoint P_sub P_notch ∧ Disjoint P_sub P_high ∧ Disjoint P_notch P_high := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext p
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hp
      by_cases hL : p ≤ L
      · exact Or.inl (Or.inl (Or.inl ⟨hp, hL⟩))
      · have hL' : L < p := Nat.lt_of_not_ge hL
        by_cases hhi : a + L ≤ p
        · exact Or.inr ⟨hp, hhi⟩
        · have hhi' : p < a + L := Nat.lt_of_not_ge hhi
          by_cases hd : p ∣ korial a L
          · exact Or.inl (Or.inl (Or.inr ⟨hp, hL', hhi', hd⟩))
          · have hlt_a : p < a := Nat.lt_of_not_ge fun ha => hd (korial_captures_window_primes ha hhi')
            exact Or.inl (Or.inr ⟨hp, hL', hlt_a, hd⟩)
    · rintro (((h | h) | h) | h) <;> exact h.1
  · rw [Finset.disjoint_left]; intro p h1 h2; simp only [Finset.mem_filter] at h1 h2; linarith
  · rw [Finset.disjoint_left]; intro p h1 h2; simp only [Finset.mem_filter] at h1 h2; linarith
  · rw [Finset.disjoint_left]; intro p h1 h2; simp only [Finset.mem_filter] at h1 h2; linarith
  · rw [Finset.disjoint_left]; intro p h1 h2; simp only [Finset.mem_filter] at h1 h2; exact h2.2.2.2 h1.2.2.2
  · rw [Finset.disjoint_left]; intro p h1 h2; simp only [Finset.mem_filter] at h1 h2; linarith
  · rw [Finset.disjoint_left]; intro p h1 h2; simp only [Finset.mem_filter] at h1 h2; linarith

/-- **`#125.6` (DC-Lock & 1-Frame Differential Cancellation on Captured Channels):** -/
theorem wOrthZ_dc_locked_on_korial_frames {p R : ℕ} (hpR : p ∣ R) (k u : ℕ) :
    wOrthZ p (k * R + u) = wOrthZ p u ∧
    wOrthZ p ((k + 1) * R + u) - wOrthZ p (k * R + u) = 0 := by
  have hiff : ∀ m : ℕ, p ∣ m * R + u ↔ p ∣ u := fun m =>
    Nat.dvd_add_right (dvd_mul_of_dvd_right hpR m)
  have h1 : wOrthZ p (k * R + u) = wOrthZ p u := by
    rw [wOrthZ_eq_ite_dvd, wOrthZ_eq_ite_dvd]; simp only [hiff k]
  have h2 : wOrthZ p ((k + 1) * R + u) = wOrthZ p u := by
    rw [wOrthZ_eq_ite_dvd, wOrthZ_eq_ite_dvd]; simp only [hiff (k + 1)]
  exact ⟨h1, by rw [h1, h2, sub_self]⟩

/-- **`#125.7` (AC Zero-Mean Cancellation Over `q` Frames on Uncaptured Channels):** -/
theorem wOrthZ_ac_zero_mean_on_uncaptured {q R : ℕ} (hq : 1 ≤ q) (hcop : Nat.Coprime q R) (u : ℕ) :
    ∑ k ∈ Finset.range q, wOrthZ q (k * R + u) = 0 := by
  have hbij : ∑ k ∈ Finset.range q, wOrthZ q (k * R + u) =
      ∑ r ∈ Finset.range q, (if r = 0 then (q : ℤ) - 1 else -1) := by
    refine Finset.sum_bij (fun k _ => (k * R + u) % q) ?_ ?_ ?_ ?_
    · intro k _; exact Finset.mem_range.mpr (Nat.mod_lt _ hq)
    · intro k₁ hk₁ k₂ hk₂ hmod
      have h1 : k₁ < q := Finset.mem_range.mp hk₁
      have h2 : k₂ < q := Finset.mem_range.mp hk₂
      have hm : k₁ * R + u ≡ k₂ * R + u [MOD q] := hmod
      have hm' : k₁ * R ≡ k₂ * R [MOD q] := Nat.ModEq.add_right_cancel' u hm
      have hm'' : k₁ ≡ k₂ [MOD q] := Nat.ModEq.cancel_right_of_coprime hcop hm'
      change k₁ % q = k₂ % q at hm''
      rwa [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hm''
    · intro r hr
      have hr_lt : r < q := Finset.mem_range.mp hr
      have hbez : (R : ℤ) * (Nat.gcdA R q) + (q : ℤ) * (Nat.gcdB R q) = 1 := by
        have h := Nat.gcd_eq_gcd_ab R q
        rw [hcop.symm.gcd_eq_one] at h; exact h.symm
      set invZ : ℤ := Nat.gcdA R q
      set targetZ : ℤ := ((r : ℤ) - (u : ℤ)) * invZ
      set kN : ℕ := (targetZ % (q : ℤ)).toNat
      have hqZ : (0 : ℤ) < (q : ℤ) := Int.natCast_pos.mpr hq
      have hmod_nn : 0 ≤ targetZ % (q : ℤ) := Int.emod_nonneg targetZ hqZ.ne'
      have hmod_lt : targetZ % (q : ℤ) < (q : ℤ) := Int.emod_lt_of_pos targetZ hqZ
      have hkN_eq : (kN : ℤ) = targetZ % (q : ℤ) := Int.toNat_of_nonneg hmod_nn
      have hkN_lt : kN < q := by exact_mod_cast (hkN_eq ▸ hmod_lt)
      refine ⟨kN, Finset.mem_range.mpr hkN_lt, ?_⟩
      have hdvdZ : (q : ℤ) ∣ ((kN * R + u : ℕ) : ℤ) - (r : ℤ) := by
        have h1 : (q : ℤ) ∣ (kN : ℤ) - targetZ := by
          rw [hkN_eq]
          refine ⟨-(targetZ / (q : ℤ)), ?_⟩
          have hdm := Int.emod_add_mul_ediv targetZ (q : ℤ)
          linarith
        have h2 : (q : ℤ) ∣ ((kN : ℤ) - targetZ) * (R : ℤ) := dvd_mul_of_dvd_left h1 (R : ℤ)
        have h3 : (q : ℤ) ∣ ((r : ℤ) - (u : ℤ)) * ((q : ℤ) * Nat.gcdB R q) :=
          dvd_mul_of_dvd_right (dvd_mul_right (q : ℤ) _) _
        have halg : ((kN * R + u : ℕ) : ℤ) - (r : ℤ) =
            ((kN : ℤ) - targetZ) * (R : ℤ) - ((r : ℤ) - (u : ℤ)) * ((q : ℤ) * Nat.gcdB R q) := by
          push_cast; dsimp only [targetZ, invZ]
          have h1R : (R : ℤ) * Nat.gcdA R q = 1 - (q : ℤ) * Nat.gcdB R q := by linarith
          calc (kN : ℤ) * (R : ℤ) + (u : ℤ) - (r : ℤ)
              = (kN : ℤ) * (R : ℤ) - ((r : ℤ) - (u : ℤ)) * ((R : ℤ) * Nat.gcdA R q + (q : ℤ) * Nat.gcdB R q) := by
                  rw [hbez, mul_one]; ring
            _ = ((kN : ℤ) - ((r : ℤ) - (u : ℤ)) * Nat.gcdA R q) * (R : ℤ) -
                  ((r : ℤ) - (u : ℤ)) * ((q : ℤ) * Nat.gcdB R q) := by ring
        rw [halg]
        exact dvd_sub h2 h3
      have hmodZ : ((kN * R + u : ℕ) : ℤ) % (q : ℤ) = (r : ℤ) % (q : ℤ) :=
        Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hdvdZ)
      have hmodN : (kN * R + u) % q = r % q := by exact_mod_cast hmodZ
      rwa [Nat.mod_eq_of_lt hr_lt] at hmodN
    · intro k _
      rw [wOrthZ_eq_ite_dvd]
      simp only [Nat.dvd_iff_mod_eq_zero]
  rw [hbij]
  have hsplit : Finset.range q = insert 0 ((Finset.range q).erase 0) :=
    (Finset.insert_erase (Finset.mem_range.mpr hq)).symm
  rw [hsplit, Finset.sum_insert (Finset.notMem_erase 0 _)]
  simp only [↓reduceIte]
  have hrest : ∑ r ∈ (Finset.range q).erase 0, (if r = 0 then (q : ℤ) - 1 else -1) =
      ∑ _r ∈ (Finset.range q).erase 0, (-1 : ℤ) :=
    Finset.sum_congr rfl fun r hr => by simp [(Finset.mem_erase.mp hr).1]
  rw [hrest, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_range.mpr hq),
    Finset.card_range, nsmul_eq_mul, Nat.cast_sub hq, Nat.cast_one]
  ring

private theorem range_dvd_card {R d : ℕ} (hd : 1 ≤ d) (hdR : d ∣ R) :
    ((Finset.range R).filter (fun n => d ∣ n)).card = R / d := by
  rw [← Finset.card_range (R / d)]
  refine Finset.card_bij (fun n _ => n / d) ?_ ?_ ?_
  · intro n hn
    simp only [Finset.mem_filter, Finset.mem_range] at hn ⊢
    rcases hdR with ⟨q, rfl⟩
    rw [Nat.mul_div_cancel_left q hd]
    exact Nat.div_lt_of_lt_mul hn.1
  · intro n₁ hn₁ n₂ hn₂ hEq
    simp only [Finset.mem_filter] at hn₁ hn₂
    rw [← Nat.mul_div_cancel' hn₁.2, ← Nat.mul_div_cancel' hn₂.2, hEq]
  · intro j hj
    simp only [Finset.mem_range] at hj
    refine ⟨d * j, ?_, Nat.mul_div_cancel_left j hd⟩
    simp only [Finset.mem_filter, Finset.mem_range]
    rcases hdR with ⟨q, rfl⟩
    rw [Nat.mul_div_cancel_left q hd] at hj
    exact ⟨Nat.mul_lt_mul_of_pos_left hj hd, dvd_mul_right d j⟩

private theorem sum_range_dvd_ind {R d : ℕ} (hd : 1 ≤ d) (hdR : d ∣ R) :
    (∑ n ∈ Finset.range R, if d ∣ n then (1 : ℤ) else 0) = ((R / d : ℕ) : ℤ) := by
  have h := Finset.card_filter (p := fun n => d ∣ n) (s := Finset.range R)
  rw [range_dvd_card hd hdR] at h
  have hZ : ((∑ n ∈ Finset.range R, if d ∣ n then (1 : ℕ) else 0 : ℕ) : ℤ) = ((R / d : ℕ) : ℤ) := by
    exact_mod_cast h.symm
  simpa only [Nat.cast_sum, apply_ite Nat.cast, Nat.cast_one, Nat.cast_zero] using hZ

/-- **`#125.8` (Full-Frame Pairwise Orthogonality & Exact Norm of `wOrthZ`):** -/
theorem wOrthZ_pairwise_orthogonal_full_frame {p q R : ℕ}
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hne : p ≠ q) (hpR : p ∣ R) (hqR : q ∣ R) :
    (∑ n ∈ Finset.range R, wOrthZ p n * wOrthZ q n) = 0 ∧
    (∑ n ∈ Finset.range R, (wOrthZ p n) ^ 2) = (R : ℤ) * ((p : ℤ) - 1) := by
  have hcop : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hne
  have hpqR : p * q ∣ R := hcop.mul_dvd_of_dvd_of_dvd hpR hqR
  have hRp : (p : ℤ) * ((R / p : ℕ) : ℤ) = (R : ℤ) := by exact_mod_cast Nat.mul_div_cancel' hpR
  have hRq : (q : ℤ) * ((R / q : ℕ) : ℤ) = (R : ℤ) := by exact_mod_cast Nat.mul_div_cancel' hqR
  have hRpq : (p : ℤ) * (q : ℤ) * ((R / (p * q) : ℕ) : ℤ) = (R : ℤ) := by
    have : (p * q) * (R / (p * q)) = R := Nat.mul_div_cancel' hpqR
    exact_mod_cast this
  constructor
  · have hterm : ∀ n : ℕ, wOrthZ p n * wOrthZ q n =
        (p : ℤ) * (q : ℤ) * (if p * q ∣ n then (1 : ℤ) else 0) -
        (p : ℤ) * (if p ∣ n then (1 : ℤ) else 0) -
        (q : ℤ) * (if q ∣ n then (1 : ℤ) else 0) + 1 := fun n => by
      rw [wOrthZ_eq_ite_dvd, wOrthZ_eq_ite_dvd]
      by_cases hpn : p ∣ n <;> by_cases hqn : q ∣ n
      · have hpqn : p * q ∣ n := hcop.mul_dvd_of_dvd_of_dvd hpn hqn
        simp only [hpn, hqn, hpqn, ↓reduceIte]; ring
      · have hnpq : ¬ (p * q ∣ n) := fun h => hqn (dvd_trans (dvd_mul_left q p) h)
        simp only [hpn, hqn, hnpq, ↓reduceIte]; ring
      · have hnpq : ¬ (p * q ∣ n) := fun h => hpn (dvd_trans (dvd_mul_right p q) h)
        simp only [hpn, hqn, hnpq, ↓reduceIte]; ring
      · have hnpq : ¬ (p * q ∣ n) := fun h => hpn (dvd_trans (dvd_mul_right p q) h)
        simp only [hpn, hqn, hnpq, ↓reduceIte]; ring
    simp_rw [hterm]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
      sum_range_dvd_ind (Nat.mul_pos hp.pos hq.pos) hpqR,
      sum_range_dvd_ind hp.pos hpR, sum_range_dvd_ind hq.pos hqR,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
      hRpq, hRp, hRq]
    ring
  · have hterm : ∀ n : ℕ, (wOrthZ p n) ^ 2 =
        ((p : ℤ) ^ 2 - 2 * (p : ℤ)) * (if p ∣ n then (1 : ℤ) else 0) + 1 := fun n => by
      rw [wOrthZ_eq_ite_dvd]
      by_cases hpn : p ∣ n <;> simp only [hpn, ↓reduceIte] <;> ring
    simp_rw [hterm]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_range_dvd_ind hp.pos hpR,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    calc ((p : ℤ) ^ 2 - 2 * (p : ℤ)) * ((R / p : ℕ) : ℤ) + (R : ℤ)
        = ((p : ℤ) - 2) * ((p : ℤ) * ((R / p : ℕ) : ℤ)) + (R : ℤ) := by ring
      _ = ((p : ℤ) - 2) * (R : ℤ) + (R : ℤ) := by rw [hRp]
      _ = (R : ℤ) * ((p : ℤ) - 1) := by ring

-- ============================================================================
-- SECTION 4: MULTI-HIT PARSEVAL ENERGY & LIGHTHOUSE DIPOLE COUPLING
-- ============================================================================

/-- **`#125.9a` (Unconditional Non-Negativity of `parsevalE2Q` — `LEG-GUARD-04`):** -/
theorem parsevalE2Q_nonneg (R Q : Finset ℕ) : 0 ≤ parsevalE2Q R Q :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- **`#125.9b` (Exact Multi-Hit Expansion of `parsevalE2Q`):** -/
theorem parsevalE2Q_expand (R Q : Finset ℕ) :
    parsevalE2Q R Q =
      (∑ q ∈ Q, (channelHitCount R q : ℚ) ^ 2) -
      2 * (R.card : ℚ) * (∑ q ∈ Q, (channelHitCount R q : ℚ) / (q : ℚ)) +
      (R.card : ℚ) ^ 2 * (∑ q ∈ Q, 1 / ((q : ℚ) ^ 2)) := by
  unfold parsevalE2Q
  have hterm : ∀ q : ℕ, ((channelHitCount R q : ℚ) - (R.card : ℚ) / (q : ℚ)) ^ 2 =
      (channelHitCount R q : ℚ) ^ 2 -
      2 * (R.card : ℚ) * ((channelHitCount R q : ℚ) / (q : ℚ)) +
      (R.card : ℚ) ^ 2 * (1 / ((q : ℚ) ^ 2)) := fun q => by ring
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]

/-- **`#125.9c` (Short-Cell Single-Hit Simplification `∑ h_q^2 = ∑ h_q`):** -/
theorem parsevalE2Q_short_cell (R Q : Finset ℕ)
    (hsingle : ∀ q ∈ Q, channelHitCount R q ≤ 1) :
    parsevalE2Q R Q =
      (∑ q ∈ Q, (channelHitCount R q : ℚ)) -
      2 * (R.card : ℚ) * (∑ q ∈ Q, (channelHitCount R q : ℚ) / (q : ℚ)) +
      (R.card : ℚ) ^ 2 * (∑ q ∈ Q, 1 / ((q : ℚ) ^ 2)) := by
  rw [parsevalE2Q_expand]
  congr 2
  refine Finset.sum_congr rfl fun q hq => ?_
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (hsingle q hq) with h0 | h1
  · simp [h0]
  · simp [h1]

/-- **`#125.10a` (Exact Filter-Bank Additivity Across Disjoint Bands):** -/
theorem parsevalE2Q_filter_bank_additive (R : Finset ℕ) (B : Finset (Finset ℕ))
    (hdisj : (B : Set (Finset ℕ)).PairwiseDisjoint id) :
    parsevalE2Q R (B.biUnion id) = ∑ band ∈ B, parsevalE2Q R band := by
  unfold parsevalE2Q
  exact Finset.sum_biUnion hdisj

/-- **`#125.10b` (K-orial Anchor Lighthouse Dipole/Antisymmetric Moment Coupling to `#119`):** -/
theorem korial_lighthouse_dipole_coupling {W R : ℕ} (hW : 6 ≤ W)
    (hKR : korialTwinCenter W ∣ R) (hR_pos : 0 < R) (m : ℕ) (χ : ℕ → ℤ)
    (h_anti : ∀ u ∈ lighthouseCoprimeSlots R, χ (R - u) = -χ u) :
    (∑ u ∈ lighthouseCoprimeSlots R, (lighthouseCenteredDipoleZ R u) ^ (2 * m + 1)) = 0 ∧
    (∑ u ∈ lighthouseCoprimeSlots R, χ u * (lighthouseCenteredDipoleZ R u) ^ (2 * m)) = 0 := by
  have h3R : 3 ≤ R := by
    have hK_ge : 210 ≤ korialTwinCenter W := by
      unfold korialTwinCenter
      have hsub := Nat.sub_add_cancel (by linarith : 1 ≤ W)
      have h1 : 5 ≤ W - 1 := by linarith
      have h2 : 7 ≤ W + 1 := by linarith
      have h12 : 30 ≤ (W - 1) * W := by nlinarith
      nlinarith
    have hK_le : korialTwinCenter W ≤ R := Nat.le_of_dvd hR_pos hKR
    linarith
  exact lighthouse_pure_int_odd_and_antisymmetric_moment_cancellation h3R m χ h_anti

end


end ExactFlickerTheorem.LegendreClosure.KorialFTDMFilterBank
