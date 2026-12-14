module

public import Goldbach.CayleyTrianglesPyelotomy
public import LimitsAndBounds.Shield_AntiShield.ThreePrimeHorizonPincer

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.OtherLocalLawsAndLimits

@[expose] public section

/-- Pure `Bool` `6k ± 1` square-root divisor loop & $O(\sqrt{n})$ primality checker (`Step256a`, fuelled by `isqrtExec n / 6 + 2`, direct `Bool` recursion). -/
def noDivisor6kLoop (n d : ℕ) : ℕ → Bool
  | 0 => false
  | fuel + 1 =>
    cond (Nat.ble (n + 1) (d * d)) true
      (cond (Nat.beq (n % d) 0 || Nat.beq (n % (d + 2)) 0) false
        (noDivisor6kLoop n (d + 6) fuel))

def isPrimeSqrtExec (n : ℕ) : Bool :=
  cond (Nat.ble n 1) false
    (cond (Nat.beq n 2 || Nat.beq n 3) true
      (cond (Nat.beq (n % 2) 0 || Nat.beq (n % 3) 0) false
        (noDivisor6kLoop n 5 (Topologies.Domains.NaturalNumbers.isqrtExec n / 6 + 2))))

/-- **Explicit Separation of Verified Midpoint Horizon `M_max` vs. Generating-Prime Ceiling `Q_max` (`v1.7.0` Repair 4):**
    Prevents conflating the verified midpoint prefix `[3, M_max]` with the upper generating-prime ceiling `Q_max`
    needed to activate every `M ∈ [3, M_max]` via `midpointGenerationWave` (`M = 30,026` already requires `q ≥ 30,293 > 30,030`). -/
structure PrefixWaveHorizonSpec where
  M_max : ℕ
  Q_max : ℕ
  h_le : M_max ≤ Q_max
  h_upper_cap : Q_max ≤ 2 * M_max - 3
  h_wave_covers : ∀ M : ℕ, 3 ≤ M → M ≤ M_max →
    ∃ q ∈ (Finset.Icc 3 Q_max).filter Nat.Prime,
      M ∈ limits.EvenToMidpointRelationships.midpointGenerationWave q
        ((Finset.Icc 3 (q - 1)).filter Nat.Prime)

/-- Pure `Bool` `6k ± 1` Goldbach witness scanner up to `d ≤ M` (direct `Bool` recursion). -/
def hasGoldbach6kLoop (M d : ℕ) : ℕ → Bool
  | 0 => false
  | fuel + 1 =>
    cond (Nat.ble (M + 1) d) false
      (cond (isPrimeSqrtExec d && isPrimeSqrtExec (2 * M - d)) true
        (cond (Nat.ble (d + 2) M && isPrimeSqrtExec (d + 2) && isPrimeSqrtExec (2 * M - (d + 2))) true
          (hasGoldbach6kLoop M (d + 6) fuel)))

def hasGoldbachMidpointExec (M : ℕ) : Bool :=
  cond (Nat.ble M 2) false
    (cond (isPrimeSqrtExec M) true
      (cond (Nat.ble 3 (2 * M - 3) && isPrimeSqrtExec (2 * M - 3)) true
        (hasGoldbach6kLoop M 5 45)))

/-- Balanced binary-tree range verifier over `[lo, hi]` (`O(log(hi - lo))` stack depth, direct `Bool` recursion). -/
def checkGoldbachRangeTree : ℕ → ℕ → ℕ → Bool
  | 0, lo, hi =>
    cond (Nat.ble lo hi) (Nat.beq lo hi && hasGoldbachMidpointExec lo) true
  | depth + 1, lo, hi =>
    cond (Nat.ble hi lo)
      (cond (Nat.beq lo hi) (hasGoldbachMidpointExec lo) true)
      (let mid := (lo + hi) / 2
       checkGoldbachRangeTree depth lo mid && checkGoldbachRangeTree depth (mid + 1) hi)

private theorem cond_eq_true_iff_local {b x y : Bool} :
    cond b x y = true ↔ (b = true ∧ x = true) ∨ (b = false ∧ y = true) := by
  cases b <;> simp

private theorem ble_true_iff_local {a b : ℕ} : Nat.ble a b = true ↔ a ≤ b :=
  Iff.of_eq Nat.ble_eq

private theorem ble_false_iff_local {a b : ℕ} : Nat.ble a b = false ↔ b < a := by
  rw [Bool.eq_false_iff, ne_eq, ble_true_iff_local]
  exact ⟨Nat.lt_of_not_ge, Nat.not_le_of_gt⟩

private theorem beq_true_iff_local {a b : ℕ} : Nat.beq a b = true ↔ a = b :=
  Iff.of_eq Nat.beq_eq

private theorem beq_false_iff_local {a b : ℕ} : Nat.beq a b = false ↔ a ≠ b := by
  rw [Bool.eq_false_iff, ne_eq, beq_true_iff_local]

private theorem mod6_block_coprime6_cases {d k : ℕ}
    (hd6 : d % 6 = 5) (hdk : d ≤ k) (hk_lt : k < d + 6)
    (hk2 : k % 2 ≠ 0) (hk3 : k % 3 ≠ 0) :
    k = d ∨ k = d + 2 := by
  set j := k - d
  have hkd_eq : k = d + j := by linarith [Nat.add_sub_of_le hdk]
  have hj_lt : j < 6 := by linarith
  have hd_div : 6 * (d / 6) + 5 = d := by
    have h := Nat.div_add_mod d 6; rw [hd6] at h; exact h
  rcases eq_or_lt_of_le (Nat.zero_le j) with hj0 | hj_pos1
  · left; linarith
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hj_pos1) with hj1 | hj_gt1
    · exfalso
      have hk_form : k = 2 * (3 * (d / 6) + 3) := by linarith
      exact hk2 (by rw [hk_form, Nat.mul_mod_right])
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hj_gt1) with hj2 | hj_gt2
      · right; linarith
      · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hj_gt2) with hj3 | hj_gt3
        · exfalso
          have hk_form : k = 2 * (3 * (d / 6) + 4) := by linarith
          exact hk2 (by rw [hk_form, Nat.mul_mod_right])
        · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hj_gt3) with hj4 | hj_gt4
          · exfalso
            have hk_form : k = 3 * (2 * (d / 6) + 3) := by linarith
            exact hk3 (by rw [hk_form, Nat.mul_mod_right])
          · exfalso
            have hk_form : k = 2 * (3 * (d / 6) + 5) := by linarith
            exact hk2 (by rw [hk_form, Nat.mul_mod_right])

private theorem noDivisor6kLoop_sound_and_complete (n d : ℕ) :
    (∀ fuel : ℕ, d % 6 = 5 → 5 ≤ d →
      (∀ k : ℕ, 5 ≤ k → k < d → k % 2 ≠ 0 → k % 3 ≠ 0 → ¬ (k ∣ n)) →
      noDivisor6kLoop n d fuel = true →
      ∀ k : ℕ, 5 ≤ k → k * k ≤ n → k % 2 ≠ 0 → k % 3 ≠ 0 → ¬ (k ∣ n)) ∧
    (∀ m : ℕ, Nat.Prime n → 5 ≤ d →
      Topologies.Domains.NaturalNumbers.isqrtExec n + 1 ≤ d + 6 * m →
      noDivisor6kLoop n d (m + 1) = true) := by
  refine ⟨?_, ?_⟩
  · intro fuel
    induction fuel generalizing d with
    | zero => intro _ _ _ hloop; simp [noDivisor6kLoop] at hloop
    | succ fuel' ih =>
      intro hd6 hd5 h_prev hloop k hk5 hkk hk2 hk3
      rw [noDivisor6kLoop, cond_eq_true_iff_local] at hloop
      rcases hloop with ⟨h_stop, _⟩ | ⟨_, h_rest⟩
      · have hn_lt_dd : n < d * d := ble_true_iff_local.mp h_stop
        have hkd : k < d := by
          by_contra h_ge
          have hdd_le_kk : d * d ≤ k * k :=
            Nat.mul_le_mul (Nat.le_of_not_gt h_ge) (Nat.le_of_not_gt h_ge)
          exact (Nat.not_lt_of_ge (hdd_le_kk.trans hkk)) hn_lt_dd
        exact h_prev k hk5 hkd hk2 hk3
      · rw [cond_eq_true_iff_local] at h_rest
        rcases h_rest with ⟨_, h_f⟩ | ⟨h_no_hit, h_rec⟩
        · simp at h_f
        · simp only [Bool.or_eq_false_iff, beq_false_iff_local] at h_no_hit
          obtain ⟨h_nd_d, h_nd_d2⟩ := h_no_hit
          have h_not_dvd_d : ¬ (d ∣ n) := fun hdvd => h_nd_d (Nat.mod_eq_zero_of_dvd hdvd)
          have h_not_dvd_d2 : ¬ ((d + 2) ∣ n) := fun hdvd => h_nd_d2 (Nat.mod_eq_zero_of_dvd hdvd)
          have hd6_next : (d + 6) % 6 = 5 := by rw [Nat.add_mod_right, hd6]
          have hd5_next : 5 ≤ d + 6 := hd5.trans (Nat.le_add_right d 6)
          have h_prev_next : ∀ m : ℕ, 5 ≤ m → m < d + 6 → m % 2 ≠ 0 → m % 3 ≠ 0 → ¬ (m ∣ n) := by
            intro m hm5 hm_lt hm2 hm3
            rcases lt_or_ge m d with hmd | hdm
            · exact h_prev m hm5 hmd hm2 hm3
            · rcases mod6_block_coprime6_cases hd6 hdm hm_lt hm2 hm3 with rfl | rfl
              · exact h_not_dvd_d
              · exact h_not_dvd_d2
          exact ih (d + 6) hd6_next hd5_next h_prev_next h_rec k hk5 hkk hk2 hk3
  · intro m
    induction m generalizing d with
    | zero =>
      intro _ _ h_reach
      rw [Nat.mul_zero, Nat.add_zero] at h_reach
      have hsq_gt := (Topologies.Domains.NaturalNumbers.isqrtExec_spec n).2
      have hdd : (Topologies.Domains.NaturalNumbers.isqrtExec n + 1) *
          (Topologies.Domains.NaturalNumbers.isqrtExec n + 1) ≤ d * d :=
        Nat.mul_le_mul h_reach h_reach
      rw [noDivisor6kLoop, cond_eq_true_iff_local]
      exact Or.inl ⟨ble_true_iff_local.mpr (by linarith), rfl⟩
    | succ m' ih =>
      intro hn_p hd5 h_reach
      rw [noDivisor6kLoop, cond_eq_true_iff_local]
      by_cases h_stop : n + 1 ≤ d * d
      · exact Or.inl ⟨ble_true_iff_local.mpr h_stop, rfl⟩
      · right
        refine ⟨ble_false_iff_local.mpr (Nat.lt_of_not_ge h_stop), ?_⟩
        rw [cond_eq_true_iff_local]
        right
        refine ⟨?_, ih (d := d + 6) hn_p (by linarith) (by linarith)⟩
        have hdd_le_n : d * d ≤ n := by linarith
        have h5d_le : 5 * d ≤ d * d := Nat.mul_le_mul_right d hd5
        have h_nd_d : n % d ≠ 0 := fun hmod0 => by
          rcases (Nat.dvd_prime hn_p).mp (Nat.dvd_of_mod_eq_zero hmod0) with rfl | rfl <;> linarith
        have h_nd_d2 : n % (d + 2) ≠ 0 := fun hmod0 => by
          rcases (Nat.dvd_prime hn_p).mp (Nat.dvd_of_mod_eq_zero hmod0) with h1 | h_eq <;> linarith
        simp only [Bool.or_eq_false_iff, beq_false_iff_local]
        exact ⟨h_nd_d, h_nd_d2⟩

theorem isPrimeSqrtExec_eq_true_iff_prime (n : ℕ) :
    isPrimeSqrtExec n = true ↔ n ∈ PrimePulseGenerator.FTDMPrimeSourceGenerator.UnifiedPrimeCarrier := by
  change isPrimeSqrtExec n = true ↔ Nat.Prime n
  constructor
  · intro hexec
    unfold isPrimeSqrtExec at hexec
    rw [cond_eq_true_iff_local] at hexec
    rcases hexec with ⟨_, hf⟩ | ⟨hn_gt1, hexec2⟩
    · simp at hf
    · have hn2 : 2 ≤ n := ble_false_iff_local.mp hn_gt1
      rw [cond_eq_true_iff_local] at hexec2
      rcases hexec2 with ⟨h23, _⟩ | ⟨hn_ne23, hexec3⟩
      · simp only [Bool.or_eq_true, beq_true_iff_local] at h23
        rcases h23 with rfl | rfl
        · exact Nat.prime_two
        · exact Nat.prime_three
      · simp only [Bool.or_eq_false_iff, beq_false_iff_local] at hn_ne23
        obtain ⟨hn_ne2, hn_ne3⟩ := hn_ne23
        rw [cond_eq_true_iff_local] at hexec3
        rcases hexec3 with ⟨_, hf⟩ | ⟨h_mod23, h_loop⟩
        · simp at hf
        · simp only [Bool.or_eq_false_iff, beq_false_iff_local] at h_mod23
          obtain ⟨hn_mod2, hn_mod3⟩ := h_mod23
          have h_no_div :=
            (noDivisor6kLoop_sound_and_complete n 5).1
              (Topologies.Domains.NaturalNumbers.isqrtExec n / 6 + 2)
              (by norm_num) le_rfl (fun k hk5 hk_lt => by exfalso; linarith) h_loop
          by_contra hn_not_p
          have hp_min : Nat.Prime n.minFac := Nat.minFac_prime (by linarith)
          have hp_dvd : n.minFac ∣ n := Nat.minFac_dvd n
          have hp_sq : n.minFac * n.minFac ≤ n := by
            simpa only [sq] using Nat.minFac_sq_le_self (by linarith : 0 < n) hn_not_p
          have hp_ne2 : n.minFac ≠ 2 := fun hp2 => hn_mod2 (Nat.mod_eq_zero_of_dvd (hp2 ▸ hp_dvd))
          have hp_ne3 : n.minFac ≠ 3 := fun hp3 => hn_mod3 (Nat.mod_eq_zero_of_dvd (hp3 ▸ hp_dvd))
          have hp_ne4 : n.minFac ≠ 4 := fun hp4 => by rw [hp4] at hp_min; norm_num at hp_min
          have hp_ge5 : 5 ≤ n.minFac := by
            rcases eq_or_lt_of_le hp_min.two_le with h2 | hgt2
            · exact False.elim (hp_ne2 h2.symm)
            · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hgt2) with h3 | hgt3
              · exact False.elim (hp_ne3 h3.symm)
              · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hgt3) with h4 | hgt4
                · exact False.elim (hp_ne4 h4.symm)
                · exact Nat.succ_le_of_lt hgt4
          have hp_mod2 : n.minFac % 2 ≠ 0 := fun hm0 =>
            hp_ne2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp_min).mp (Nat.dvd_of_mod_eq_zero hm0)).symm
          have hp_mod3 : n.minFac % 3 ≠ 0 := fun hm0 =>
            hp_ne3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp_min).mp (Nat.dvd_of_mod_eq_zero hm0)).symm
          exact h_no_div n.minFac hp_ge5 hp_sq hp_mod2 hp_mod3 hp_dvd
  · intro hn_p
    unfold isPrimeSqrtExec
    rw [cond_eq_true_iff_local]; right
    refine ⟨ble_false_iff_local.mpr hn_p.two_le, ?_⟩
    rw [cond_eq_true_iff_local]
    by_cases h23 : n = 2 ∨ n = 3
    · left; simp only [Bool.or_eq_true, beq_true_iff_local]; exact ⟨h23, trivial⟩
    · right
      have hn_ne2 : n ≠ 2 := fun h => h23 (Or.inl h)
      have hn_ne3 : n ≠ 3 := fun h => h23 (Or.inr h)
      refine ⟨by simp only [Bool.or_eq_false_iff, beq_false_iff_local]; exact ⟨hn_ne2, hn_ne3⟩, ?_⟩
      rw [cond_eq_true_iff_local]; right
      have hn_mod2 : n % 2 ≠ 0 := fun hm0 =>
        hn_ne2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hn_p).mp (Nat.dvd_of_mod_eq_zero hm0)).symm
      have hn_mod3 : n % 3 ≠ 0 := fun hm0 =>
        hn_ne3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hn_p).mp (Nat.dvd_of_mod_eq_zero hm0)).symm
      refine ⟨by simp only [Bool.or_eq_false_iff, beq_false_iff_local]; exact ⟨hn_mod2, hn_mod3⟩, ?_⟩
      set S := Topologies.Domains.NaturalNumbers.isqrtExec n
      have hdiv := Nat.div_add_mod S 6
      have hmod : S % 6 < 6 := Nat.mod_lt S (by norm_num)
      exact (noDivisor6kLoop_sound_and_complete n 5).2 (S / 6 + 1) hn_p le_rfl (by linarith)

private theorem hasGoldbach6kLoop_sound {M d fuel : ℕ}
    (hloop : hasGoldbach6kLoop M d fuel = true) :
    Nonempty (limits.PrimeToPrimeComplementRelationships.GoldbachPrimePair (2 * M)) := by
  induction fuel generalizing d with
  | zero => simp [hasGoldbach6kLoop] at hloop
  | succ fuel' ih =>
    rw [hasGoldbach6kLoop, cond_eq_true_iff_local] at hloop
    rcases hloop with ⟨_, hf⟩ | ⟨hd_le_M, hrest⟩
    · simp at hf
    · have hdM : d ≤ M := Nat.le_of_lt_succ (ble_false_iff_local.mp hd_le_M)
      rw [cond_eq_true_iff_local] at hrest
      rcases hrest with ⟨h_hit1, _⟩ | ⟨_, hrest2⟩
      · simp only [Bool.and_eq_true] at h_hit1
        have hp1 := (isPrimeSqrtExec_eq_true_iff_prime d).mp h_hit1.1
        have hp2 := (isPrimeSqrtExec_eq_true_iff_prime (2 * M - d)).mp h_hit1.2
        have hsub : 2 * M - d + d = 2 * M := Nat.sub_add_cancel (by linarith)
        exact ⟨{ p₁ := d, p₂ := 2 * M - d, hp₁ := hp1, hp₂ := hp2, h_le := by linarith, h_sum := by linarith }⟩
      · rw [cond_eq_true_iff_local] at hrest2
        rcases hrest2 with ⟨h_hit2, _⟩ | ⟨_, hrec⟩
        · simp only [Bool.and_eq_true, ble_true_iff_local] at h_hit2
          obtain ⟨⟨hd2M, hp1_b⟩, hp2_b⟩ := h_hit2
          have hp1 := (isPrimeSqrtExec_eq_true_iff_prime (d + 2)).mp hp1_b
          have hp2 := (isPrimeSqrtExec_eq_true_iff_prime (2 * M - (d + 2))).mp hp2_b
          have hsub : 2 * M - (d + 2) + (d + 2) = 2 * M := Nat.sub_add_cancel (by linarith)
          exact ⟨{ p₁ := d + 2, p₂ := 2 * M - (d + 2), hp₁ := hp1, hp₂ := hp2, h_le := by linarith, h_sum := by linarith }⟩
        · exact ih hrec

private theorem hasGoldbachMidpointExec_sound {M : ℕ}
    (hok : hasGoldbachMidpointExec M = true) :
    Nonempty (limits.PrimeToPrimeComplementRelationships.GoldbachPrimePair (2 * M)) := by
  unfold hasGoldbachMidpointExec at hok
  rw [cond_eq_true_iff_local] at hok
  rcases hok with ⟨_, hf⟩ | ⟨hM_gt2, hrest⟩
  · simp at hf
  · have hM3 : 3 ≤ M := ble_false_iff_local.mp hM_gt2
    rw [cond_eq_true_iff_local] at hrest
    rcases hrest with ⟨hpM_b, _⟩ | ⟨_, hrest2⟩
    · have hpM := (isPrimeSqrtExec_eq_true_iff_prime M).mp hpM_b
      exact ⟨{ p₁ := M, p₂ := M, hp₁ := hpM, hp₂ := hpM, h_le := le_rfl, h_sum := (two_mul M).symm }⟩
    · rw [cond_eq_true_iff_local] at hrest2
      rcases hrest2 with ⟨h3_hit, _⟩ | ⟨_, hloop⟩
      · simp only [Bool.and_eq_true, ble_true_iff_local] at h3_hit
        have hp2 := (isPrimeSqrtExec_eq_true_iff_prime (2 * M - 3)).mp h3_hit.2
        have hsub : 2 * M - 3 + 3 = 2 * M := Nat.sub_add_cancel (by linarith)
        exact ⟨{ p₁ := 3, p₂ := 2 * M - 3, hp₁ := Nat.prime_three, hp₂ := hp2, h_le := h3_hit.1, h_sum := by linarith }⟩
      · exact hasGoldbach6kLoop_sound hloop

private theorem checkGoldbachRangeTree_sound (depth lo hi M : ℕ)
    (hok : checkGoldbachRangeTree depth lo hi = true)
    (hlo : lo ≤ M) (hhi : M ≤ hi) :
    hasGoldbachMidpointExec M = true := by
  induction depth generalizing lo hi with
  | zero =>
    unfold checkGoldbachRangeTree at hok
    have hble : Nat.ble lo hi = true := ble_true_iff_local.mpr (hlo.trans hhi)
    rw [hble] at hok
    simp only [Bool.cond_true, Bool.and_eq_true, beq_true_iff_local] at hok
    have hM_eq : M = lo := le_antisymm (hhi.trans (le_of_eq hok.1.symm)) hlo
    rw [hM_eq]
    exact hok.2
  | succ d ih =>
    unfold checkGoldbachRangeTree at hok
    cases h_hi_lo : Nat.ble hi lo
    · rw [h_hi_lo] at hok
      simp only [Bool.cond_false, Bool.and_eq_true] at hok
      rcases le_or_gt M ((lo + hi) / 2) with h_left | h_right
      · exact ih lo ((lo + hi) / 2) hok.1 hlo h_left
      · exact ih ((lo + hi) / 2 + 1) hi hok.2 (Nat.succ_le_of_lt h_right) hhi
    · rw [h_hi_lo] at hok
      have h_eq : lo = hi := le_antisymm (hlo.trans hhi) (ble_true_iff_local.mp h_hi_lo)
      have hbeq : Nat.beq lo hi = true := beq_true_iff_local.mpr h_eq
      rw [hbeq] at hok
      simp only [Bool.cond_true] at hok
      have hM_eq : M = lo := le_antisymm (hhi.trans (le_of_eq h_eq.symm)) hlo
      rwa [hM_eq]

private theorem range_exec_join {lo mid hi : ℕ}
    (h1 : ∀ M, lo ≤ M → M ≤ mid → hasGoldbachMidpointExec M = true)
    (h2 : ∀ M, mid + 1 ≤ M → M ≤ hi → hasGoldbachMidpointExec M = true) :
    ∀ M, lo ≤ M → M ≤ hi → hasGoldbachMidpointExec M = true := fun M hlo hhi =>
  (le_or_gt M mid).elim (fun h => h1 M hlo h) (fun h => h2 M (Nat.succ_le_of_lt h) hhi)

private theorem range_tree_sound {d lo hi : ℕ}
    (hok : checkGoldbachRangeTree d lo hi = true) :
    ∀ M, lo ≤ M → M ≤ hi → hasGoldbachMidpointExec M = true :=
  fun M hlo hhi => checkGoldbachRangeTree_sound d lo hi M hok hlo hhi

private theorem range_block8 {lo m1 m2 m3 m4 m5 m6 m7 hi : ℕ}
    (c1 : checkGoldbachRangeTree 8 lo m1 = true)
    (c2 : checkGoldbachRangeTree 8 (m1 + 1) m2 = true)
    (c3 : checkGoldbachRangeTree 8 (m2 + 1) m3 = true)
    (c4 : checkGoldbachRangeTree 8 (m3 + 1) m4 = true)
    (c5 : checkGoldbachRangeTree 8 (m4 + 1) m5 = true)
    (c6 : checkGoldbachRangeTree 8 (m5 + 1) m6 = true)
    (c7 : checkGoldbachRangeTree 8 (m6 + 1) m7 = true)
    (c8 : checkGoldbachRangeTree 8 (m7 + 1) hi = true) :
    ∀ M, lo ≤ M → M ≤ hi → hasGoldbachMidpointExec M = true :=
  range_exec_join
    (range_exec_join
      (range_exec_join (range_tree_sound c1) (range_tree_sound c2))
      (range_exec_join (range_tree_sound c3) (range_tree_sound c4)))
    (range_exec_join
      (range_exec_join (range_tree_sound c5) (range_tree_sound c6))
      (range_exec_join (range_tree_sound c7) (range_tree_sound c8)))

private theorem range_block16 {lo m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15 hi : ℕ}
    (c1 : checkGoldbachRangeTree 7 lo m1 = true)
    (c2 : checkGoldbachRangeTree 7 (m1 + 1) m2 = true)
    (c3 : checkGoldbachRangeTree 7 (m2 + 1) m3 = true)
    (c4 : checkGoldbachRangeTree 7 (m3 + 1) m4 = true)
    (c5 : checkGoldbachRangeTree 7 (m4 + 1) m5 = true)
    (c6 : checkGoldbachRangeTree 7 (m5 + 1) m6 = true)
    (c7 : checkGoldbachRangeTree 7 (m6 + 1) m7 = true)
    (c8 : checkGoldbachRangeTree 7 (m7 + 1) m8 = true)
    (c9 : checkGoldbachRangeTree 7 (m8 + 1) m9 = true)
    (c10 : checkGoldbachRangeTree 7 (m9 + 1) m10 = true)
    (c11 : checkGoldbachRangeTree 7 (m10 + 1) m11 = true)
    (c12 : checkGoldbachRangeTree 7 (m11 + 1) m12 = true)
    (c13 : checkGoldbachRangeTree 7 (m12 + 1) m13 = true)
    (c14 : checkGoldbachRangeTree 7 (m13 + 1) m14 = true)
    (c15 : checkGoldbachRangeTree 7 (m14 + 1) m15 = true)
    (c16 : checkGoldbachRangeTree 7 (m15 + 1) hi = true) :
    ∀ M, lo ≤ M → M ≤ hi → hasGoldbachMidpointExec M = true :=
  range_exec_join
    (range_exec_join
      (range_exec_join
        (range_exec_join (range_tree_sound c1) (range_tree_sound c2))
        (range_exec_join (range_tree_sound c3) (range_tree_sound c4)))
      (range_exec_join
        (range_exec_join (range_tree_sound c5) (range_tree_sound c6))
        (range_exec_join (range_tree_sound c7) (range_tree_sound c8))))
    (range_exec_join
      (range_exec_join
        (range_exec_join (range_tree_sound c9) (range_tree_sound c10))
        (range_exec_join (range_tree_sound c11) (range_tree_sound c12)))
      (range_exec_join
        (range_exec_join (range_tree_sound c13) (range_tree_sound c14))
        (range_exec_join (range_tree_sound c15) (range_tree_sound c16))))

private theorem goldbach_chunk_01_1 : checkGoldbachRangeTree 8 3 252 = true := rfl
private theorem goldbach_chunk_01_2 : checkGoldbachRangeTree 8 253 502 = true := rfl
private theorem goldbach_chunk_01_3 : checkGoldbachRangeTree 8 503 752 = true := rfl
private theorem goldbach_chunk_01_4 : checkGoldbachRangeTree 8 753 1002 = true := rfl
private theorem goldbach_chunk_01_5 : checkGoldbachRangeTree 8 1003 1252 = true := rfl
private theorem goldbach_chunk_01_6 : checkGoldbachRangeTree 8 1253 1502 = true := rfl
private theorem goldbach_chunk_01_7 : checkGoldbachRangeTree 8 1503 1752 = true := rfl
private theorem goldbach_chunk_01_8 : checkGoldbachRangeTree 8 1753 2002 = true := rfl
private theorem goldbach_chunk_02_1 : checkGoldbachRangeTree 8 2003 2252 = true := rfl
private theorem goldbach_chunk_02_2 : checkGoldbachRangeTree 8 2253 2502 = true := rfl
private theorem goldbach_chunk_02_3 : checkGoldbachRangeTree 8 2503 2752 = true := rfl
private theorem goldbach_chunk_02_4 : checkGoldbachRangeTree 8 2753 3002 = true := rfl
private theorem goldbach_chunk_02_5 : checkGoldbachRangeTree 8 3003 3252 = true := rfl
private theorem goldbach_chunk_02_6 : checkGoldbachRangeTree 8 3253 3502 = true := rfl
private theorem goldbach_chunk_02_7 : checkGoldbachRangeTree 8 3503 3752 = true := rfl
private theorem goldbach_chunk_02_8 : checkGoldbachRangeTree 8 3753 4002 = true := rfl
private theorem goldbach_chunk_03_1 : checkGoldbachRangeTree 8 4003 4252 = true := rfl
private theorem goldbach_chunk_03_2 : checkGoldbachRangeTree 8 4253 4502 = true := rfl
private theorem goldbach_chunk_03_3 : checkGoldbachRangeTree 8 4503 4752 = true := rfl
private theorem goldbach_chunk_03_4 : checkGoldbachRangeTree 8 4753 5002 = true := rfl
private theorem goldbach_chunk_03_5 : checkGoldbachRangeTree 8 5003 5252 = true := rfl
private theorem goldbach_chunk_03_6 : checkGoldbachRangeTree 8 5253 5502 = true := rfl
private theorem goldbach_chunk_03_7 : checkGoldbachRangeTree 8 5503 5752 = true := rfl
private theorem goldbach_chunk_03_8 : checkGoldbachRangeTree 8 5753 6002 = true := rfl
private theorem goldbach_chunk_04_1 : checkGoldbachRangeTree 8 6003 6252 = true := rfl
private theorem goldbach_chunk_04_2 : checkGoldbachRangeTree 8 6253 6502 = true := rfl
private theorem goldbach_chunk_04_3 : checkGoldbachRangeTree 8 6503 6752 = true := rfl
private theorem goldbach_chunk_04_4 : checkGoldbachRangeTree 8 6753 7002 = true := rfl
private theorem goldbach_chunk_04_5 : checkGoldbachRangeTree 8 7003 7252 = true := rfl
private theorem goldbach_chunk_04_6 : checkGoldbachRangeTree 8 7253 7502 = true := rfl
private theorem goldbach_chunk_04_7 : checkGoldbachRangeTree 8 7503 7752 = true := rfl
private theorem goldbach_chunk_04_8 : checkGoldbachRangeTree 8 7753 8002 = true := rfl
private theorem goldbach_chunk_05_1 : checkGoldbachRangeTree 8 8003 8252 = true := rfl
private theorem goldbach_chunk_05_2 : checkGoldbachRangeTree 8 8253 8502 = true := rfl
private theorem goldbach_chunk_05_3 : checkGoldbachRangeTree 8 8503 8752 = true := rfl
private theorem goldbach_chunk_05_4 : checkGoldbachRangeTree 8 8753 9002 = true := rfl
private theorem goldbach_chunk_05_5 : checkGoldbachRangeTree 8 9003 9252 = true := rfl
private theorem goldbach_chunk_05_6 : checkGoldbachRangeTree 8 9253 9502 = true := rfl
private theorem goldbach_chunk_05_7 : checkGoldbachRangeTree 8 9503 9752 = true := rfl
private theorem goldbach_chunk_05_8 : checkGoldbachRangeTree 8 9753 10002 = true := rfl
private theorem goldbach_chunk_06_1 : checkGoldbachRangeTree 8 10003 10252 = true := rfl
private theorem goldbach_chunk_06_2 : checkGoldbachRangeTree 8 10253 10502 = true := rfl
private theorem goldbach_chunk_06_3 : checkGoldbachRangeTree 8 10503 10752 = true := rfl
private theorem goldbach_chunk_06_4 : checkGoldbachRangeTree 8 10753 11002 = true := rfl
private theorem goldbach_chunk_06_5 : checkGoldbachRangeTree 8 11003 11252 = true := rfl
private theorem goldbach_chunk_06_6 : checkGoldbachRangeTree 8 11253 11502 = true := rfl
private theorem goldbach_chunk_06_7 : checkGoldbachRangeTree 8 11503 11752 = true := rfl
private theorem goldbach_chunk_06_8 : checkGoldbachRangeTree 8 11753 12002 = true := rfl
private theorem goldbach_chunk_07_1 : checkGoldbachRangeTree 8 12003 12252 = true := rfl
private theorem goldbach_chunk_07_2 : checkGoldbachRangeTree 8 12253 12502 = true := rfl
private theorem goldbach_chunk_07_3 : checkGoldbachRangeTree 8 12503 12752 = true := rfl
private theorem goldbach_chunk_07_4 : checkGoldbachRangeTree 8 12753 13002 = true := rfl
private theorem goldbach_chunk_07_5 : checkGoldbachRangeTree 8 13003 13252 = true := rfl
private theorem goldbach_chunk_07_6 : checkGoldbachRangeTree 8 13253 13502 = true := rfl
private theorem goldbach_chunk_07_7 : checkGoldbachRangeTree 8 13503 13752 = true := rfl
private theorem goldbach_chunk_07_8 : checkGoldbachRangeTree 8 13753 14002 = true := rfl
private theorem goldbach_chunk_08_1 : checkGoldbachRangeTree 8 14003 14252 = true := rfl
private theorem goldbach_chunk_08_2 : checkGoldbachRangeTree 8 14253 14502 = true := rfl
private theorem goldbach_chunk_08_3 : checkGoldbachRangeTree 8 14503 14752 = true := rfl
private theorem goldbach_chunk_08_4 : checkGoldbachRangeTree 8 14753 15002 = true := rfl
private theorem goldbach_chunk_08_5 : checkGoldbachRangeTree 8 15003 15252 = true := rfl
private theorem goldbach_chunk_08_6 : checkGoldbachRangeTree 8 15253 15502 = true := rfl
private theorem goldbach_chunk_08_7 : checkGoldbachRangeTree 8 15503 15752 = true := rfl
private theorem goldbach_chunk_08_8 : checkGoldbachRangeTree 8 15753 16002 = true := rfl
private theorem goldbach_chunk_09_01 : checkGoldbachRangeTree 7 16003 16127 = true := rfl
private theorem goldbach_chunk_09_02 : checkGoldbachRangeTree 7 16128 16252 = true := rfl
private theorem goldbach_chunk_09_03 : checkGoldbachRangeTree 7 16253 16377 = true := rfl
private theorem goldbach_chunk_09_04 : checkGoldbachRangeTree 7 16378 16502 = true := rfl
private theorem goldbach_chunk_09_05 : checkGoldbachRangeTree 7 16503 16627 = true := rfl
private theorem goldbach_chunk_09_06 : checkGoldbachRangeTree 7 16628 16752 = true := rfl
private theorem goldbach_chunk_09_07 : checkGoldbachRangeTree 7 16753 16877 = true := rfl
private theorem goldbach_chunk_09_08 : checkGoldbachRangeTree 7 16878 17002 = true := rfl
private theorem goldbach_chunk_09_09 : checkGoldbachRangeTree 7 17003 17127 = true := rfl
private theorem goldbach_chunk_09_10 : checkGoldbachRangeTree 7 17128 17252 = true := rfl
private theorem goldbach_chunk_09_11 : checkGoldbachRangeTree 7 17253 17377 = true := rfl
private theorem goldbach_chunk_09_12 : checkGoldbachRangeTree 7 17378 17502 = true := rfl
private theorem goldbach_chunk_09_13 : checkGoldbachRangeTree 7 17503 17627 = true := rfl
private theorem goldbach_chunk_09_14 : checkGoldbachRangeTree 7 17628 17752 = true := rfl
private theorem goldbach_chunk_09_15 : checkGoldbachRangeTree 7 17753 17877 = true := rfl
private theorem goldbach_chunk_09_16 : checkGoldbachRangeTree 7 17878 18002 = true := rfl
private theorem goldbach_chunk_10_01 : checkGoldbachRangeTree 7 18003 18127 = true := rfl
private theorem goldbach_chunk_10_02 : checkGoldbachRangeTree 7 18128 18252 = true := rfl
private theorem goldbach_chunk_10_03 : checkGoldbachRangeTree 7 18253 18377 = true := rfl
private theorem goldbach_chunk_10_04 : checkGoldbachRangeTree 7 18378 18502 = true := rfl
private theorem goldbach_chunk_10_05 : checkGoldbachRangeTree 7 18503 18627 = true := rfl
private theorem goldbach_chunk_10_06 : checkGoldbachRangeTree 7 18628 18752 = true := rfl
private theorem goldbach_chunk_10_07 : checkGoldbachRangeTree 7 18753 18877 = true := rfl
private theorem goldbach_chunk_10_08 : checkGoldbachRangeTree 7 18878 19002 = true := rfl
private theorem goldbach_chunk_10_09 : checkGoldbachRangeTree 7 19003 19127 = true := rfl
private theorem goldbach_chunk_10_10 : checkGoldbachRangeTree 7 19128 19252 = true := rfl
private theorem goldbach_chunk_10_11 : checkGoldbachRangeTree 7 19253 19377 = true := rfl
private theorem goldbach_chunk_10_12 : checkGoldbachRangeTree 7 19378 19502 = true := rfl
private theorem goldbach_chunk_10_13 : checkGoldbachRangeTree 7 19503 19627 = true := rfl
private theorem goldbach_chunk_10_14 : checkGoldbachRangeTree 7 19628 19752 = true := rfl
private theorem goldbach_chunk_10_15 : checkGoldbachRangeTree 7 19753 19877 = true := rfl
private theorem goldbach_chunk_10_16 : checkGoldbachRangeTree 7 19878 20002 = true := rfl
private theorem goldbach_chunk_11_01 : checkGoldbachRangeTree 7 20003 20127 = true := rfl
private theorem goldbach_chunk_11_02 : checkGoldbachRangeTree 7 20128 20252 = true := rfl
private theorem goldbach_chunk_11_03 : checkGoldbachRangeTree 7 20253 20377 = true := rfl
private theorem goldbach_chunk_11_04 : checkGoldbachRangeTree 7 20378 20502 = true := rfl
private theorem goldbach_chunk_11_05 : checkGoldbachRangeTree 7 20503 20627 = true := rfl
private theorem goldbach_chunk_11_06 : checkGoldbachRangeTree 7 20628 20752 = true := rfl
private theorem goldbach_chunk_11_07 : checkGoldbachRangeTree 7 20753 20877 = true := rfl
private theorem goldbach_chunk_11_08 : checkGoldbachRangeTree 7 20878 21002 = true := rfl
private theorem goldbach_chunk_11_09 : checkGoldbachRangeTree 7 21003 21127 = true := rfl
private theorem goldbach_chunk_11_10 : checkGoldbachRangeTree 7 21128 21252 = true := rfl
private theorem goldbach_chunk_11_11 : checkGoldbachRangeTree 7 21253 21377 = true := rfl
private theorem goldbach_chunk_11_12 : checkGoldbachRangeTree 7 21378 21502 = true := rfl
private theorem goldbach_chunk_11_13 : checkGoldbachRangeTree 7 21503 21627 = true := rfl
private theorem goldbach_chunk_11_14 : checkGoldbachRangeTree 7 21628 21752 = true := rfl
private theorem goldbach_chunk_11_15 : checkGoldbachRangeTree 7 21753 21877 = true := rfl
private theorem goldbach_chunk_11_16 : checkGoldbachRangeTree 7 21878 22002 = true := rfl
private theorem goldbach_chunk_12_01 : checkGoldbachRangeTree 7 22003 22127 = true := rfl
private theorem goldbach_chunk_12_02 : checkGoldbachRangeTree 7 22128 22252 = true := rfl
private theorem goldbach_chunk_12_03 : checkGoldbachRangeTree 7 22253 22377 = true := rfl
private theorem goldbach_chunk_12_04 : checkGoldbachRangeTree 7 22378 22502 = true := rfl
private theorem goldbach_chunk_12_05 : checkGoldbachRangeTree 7 22503 22627 = true := rfl
private theorem goldbach_chunk_12_06 : checkGoldbachRangeTree 7 22628 22752 = true := rfl
private theorem goldbach_chunk_12_07 : checkGoldbachRangeTree 7 22753 22877 = true := rfl
private theorem goldbach_chunk_12_08 : checkGoldbachRangeTree 7 22878 23002 = true := rfl
private theorem goldbach_chunk_12_09 : checkGoldbachRangeTree 7 23003 23127 = true := rfl
private theorem goldbach_chunk_12_10 : checkGoldbachRangeTree 7 23128 23252 = true := rfl
private theorem goldbach_chunk_12_11 : checkGoldbachRangeTree 7 23253 23377 = true := rfl
private theorem goldbach_chunk_12_12 : checkGoldbachRangeTree 7 23378 23502 = true := rfl
private theorem goldbach_chunk_12_13 : checkGoldbachRangeTree 7 23503 23627 = true := rfl
private theorem goldbach_chunk_12_14 : checkGoldbachRangeTree 7 23628 23752 = true := rfl
private theorem goldbach_chunk_12_15 : checkGoldbachRangeTree 7 23753 23877 = true := rfl
private theorem goldbach_chunk_12_16 : checkGoldbachRangeTree 7 23878 24002 = true := rfl
private theorem goldbach_chunk_13_01 : checkGoldbachRangeTree 7 24003 24127 = true := rfl
private theorem goldbach_chunk_13_02 : checkGoldbachRangeTree 7 24128 24252 = true := rfl
private theorem goldbach_chunk_13_03 : checkGoldbachRangeTree 7 24253 24377 = true := rfl
private theorem goldbach_chunk_13_04 : checkGoldbachRangeTree 7 24378 24502 = true := rfl
private theorem goldbach_chunk_13_05 : checkGoldbachRangeTree 7 24503 24627 = true := rfl
private theorem goldbach_chunk_13_06 : checkGoldbachRangeTree 7 24628 24752 = true := rfl
private theorem goldbach_chunk_13_07 : checkGoldbachRangeTree 7 24753 24877 = true := rfl
private theorem goldbach_chunk_13_08 : checkGoldbachRangeTree 7 24878 25002 = true := rfl
private theorem goldbach_chunk_13_09 : checkGoldbachRangeTree 7 25003 25127 = true := rfl
private theorem goldbach_chunk_13_10 : checkGoldbachRangeTree 7 25128 25252 = true := rfl
private theorem goldbach_chunk_13_11 : checkGoldbachRangeTree 7 25253 25377 = true := rfl
private theorem goldbach_chunk_13_12 : checkGoldbachRangeTree 7 25378 25502 = true := rfl
private theorem goldbach_chunk_13_13 : checkGoldbachRangeTree 7 25503 25627 = true := rfl
private theorem goldbach_chunk_13_14 : checkGoldbachRangeTree 7 25628 25752 = true := rfl
private theorem goldbach_chunk_13_15 : checkGoldbachRangeTree 7 25753 25877 = true := rfl
private theorem goldbach_chunk_13_16 : checkGoldbachRangeTree 7 25878 26002 = true := rfl
private theorem goldbach_chunk_14_01 : checkGoldbachRangeTree 7 26003 26127 = true := rfl
private theorem goldbach_chunk_14_02 : checkGoldbachRangeTree 7 26128 26252 = true := rfl
private theorem goldbach_chunk_14_03 : checkGoldbachRangeTree 7 26253 26377 = true := rfl
private theorem goldbach_chunk_14_04 : checkGoldbachRangeTree 7 26378 26502 = true := rfl
private theorem goldbach_chunk_14_05 : checkGoldbachRangeTree 7 26503 26627 = true := rfl
private theorem goldbach_chunk_14_06 : checkGoldbachRangeTree 7 26628 26752 = true := rfl
private theorem goldbach_chunk_14_07 : checkGoldbachRangeTree 7 26753 26877 = true := rfl
private theorem goldbach_chunk_14_08 : checkGoldbachRangeTree 7 26878 27002 = true := rfl
private theorem goldbach_chunk_14_09 : checkGoldbachRangeTree 7 27003 27127 = true := rfl
private theorem goldbach_chunk_14_10 : checkGoldbachRangeTree 7 27128 27252 = true := rfl
private theorem goldbach_chunk_14_11 : checkGoldbachRangeTree 7 27253 27377 = true := rfl
private theorem goldbach_chunk_14_12 : checkGoldbachRangeTree 7 27378 27502 = true := rfl
private theorem goldbach_chunk_14_13 : checkGoldbachRangeTree 7 27503 27627 = true := rfl
private theorem goldbach_chunk_14_14 : checkGoldbachRangeTree 7 27628 27752 = true := rfl
private theorem goldbach_chunk_14_15 : checkGoldbachRangeTree 7 27753 27877 = true := rfl
private theorem goldbach_chunk_14_16 : checkGoldbachRangeTree 7 27878 28002 = true := rfl
private theorem goldbach_chunk_15_01 : checkGoldbachRangeTree 7 28003 28127 = true := rfl
private theorem goldbach_chunk_15_02 : checkGoldbachRangeTree 7 28128 28252 = true := rfl
private theorem goldbach_chunk_15_03 : checkGoldbachRangeTree 7 28253 28377 = true := rfl
private theorem goldbach_chunk_15_04 : checkGoldbachRangeTree 7 28378 28502 = true := rfl
private theorem goldbach_chunk_15_05 : checkGoldbachRangeTree 7 28503 28627 = true := rfl
private theorem goldbach_chunk_15_06 : checkGoldbachRangeTree 7 28628 28752 = true := rfl
private theorem goldbach_chunk_15_07 : checkGoldbachRangeTree 7 28753 28877 = true := rfl
private theorem goldbach_chunk_15_08 : checkGoldbachRangeTree 7 28878 29002 = true := rfl
private theorem goldbach_chunk_15_09 : checkGoldbachRangeTree 7 29003 29127 = true := rfl
private theorem goldbach_chunk_15_10 : checkGoldbachRangeTree 7 29128 29252 = true := rfl
private theorem goldbach_chunk_15_11 : checkGoldbachRangeTree 7 29253 29377 = true := rfl
private theorem goldbach_chunk_15_12 : checkGoldbachRangeTree 7 29378 29502 = true := rfl
private theorem goldbach_chunk_15_13 : checkGoldbachRangeTree 7 29503 29627 = true := rfl
private theorem goldbach_chunk_15_14 : checkGoldbachRangeTree 7 29628 29752 = true := rfl
private theorem goldbach_chunk_15_15 : checkGoldbachRangeTree 7 29753 29877 = true := rfl
private theorem goldbach_chunk_15_16 : checkGoldbachRangeTree 7 29878 30002 = true := rfl
private theorem goldbach_chunk_15_17 : checkGoldbachRangeTree 7 30003 30030 = true := rfl

private theorem goldbach_block_01 : ∀ M, 3 ≤ M → M ≤ 2002 → hasGoldbachMidpointExec M = true := range_block8 goldbach_chunk_01_1 goldbach_chunk_01_2 goldbach_chunk_01_3 goldbach_chunk_01_4 goldbach_chunk_01_5 goldbach_chunk_01_6 goldbach_chunk_01_7 goldbach_chunk_01_8
private theorem goldbach_block_02 : ∀ M, 2003 ≤ M → M ≤ 4002 → hasGoldbachMidpointExec M = true := range_block8 goldbach_chunk_02_1 goldbach_chunk_02_2 goldbach_chunk_02_3 goldbach_chunk_02_4 goldbach_chunk_02_5 goldbach_chunk_02_6 goldbach_chunk_02_7 goldbach_chunk_02_8
private theorem goldbach_block_03 : ∀ M, 4003 ≤ M → M ≤ 6002 → hasGoldbachMidpointExec M = true := range_block8 goldbach_chunk_03_1 goldbach_chunk_03_2 goldbach_chunk_03_3 goldbach_chunk_03_4 goldbach_chunk_03_5 goldbach_chunk_03_6 goldbach_chunk_03_7 goldbach_chunk_03_8
private theorem goldbach_block_04 : ∀ M, 6003 ≤ M → M ≤ 8002 → hasGoldbachMidpointExec M = true := range_block8 goldbach_chunk_04_1 goldbach_chunk_04_2 goldbach_chunk_04_3 goldbach_chunk_04_4 goldbach_chunk_04_5 goldbach_chunk_04_6 goldbach_chunk_04_7 goldbach_chunk_04_8
private theorem goldbach_block_05 : ∀ M, 8003 ≤ M → M ≤ 10002 → hasGoldbachMidpointExec M = true := range_block8 goldbach_chunk_05_1 goldbach_chunk_05_2 goldbach_chunk_05_3 goldbach_chunk_05_4 goldbach_chunk_05_5 goldbach_chunk_05_6 goldbach_chunk_05_7 goldbach_chunk_05_8
private theorem goldbach_block_06 : ∀ M, 10003 ≤ M → M ≤ 12002 → hasGoldbachMidpointExec M = true := range_block8 goldbach_chunk_06_1 goldbach_chunk_06_2 goldbach_chunk_06_3 goldbach_chunk_06_4 goldbach_chunk_06_5 goldbach_chunk_06_6 goldbach_chunk_06_7 goldbach_chunk_06_8
private theorem goldbach_block_07 : ∀ M, 12003 ≤ M → M ≤ 14002 → hasGoldbachMidpointExec M = true := range_block8 goldbach_chunk_07_1 goldbach_chunk_07_2 goldbach_chunk_07_3 goldbach_chunk_07_4 goldbach_chunk_07_5 goldbach_chunk_07_6 goldbach_chunk_07_7 goldbach_chunk_07_8
private theorem goldbach_block_08 : ∀ M, 14003 ≤ M → M ≤ 16002 → hasGoldbachMidpointExec M = true := range_block8 goldbach_chunk_08_1 goldbach_chunk_08_2 goldbach_chunk_08_3 goldbach_chunk_08_4 goldbach_chunk_08_5 goldbach_chunk_08_6 goldbach_chunk_08_7 goldbach_chunk_08_8
private theorem goldbach_block_09 : ∀ M, 16003 ≤ M → M ≤ 18002 → hasGoldbachMidpointExec M = true := range_block16 goldbach_chunk_09_01 goldbach_chunk_09_02 goldbach_chunk_09_03 goldbach_chunk_09_04 goldbach_chunk_09_05 goldbach_chunk_09_06 goldbach_chunk_09_07 goldbach_chunk_09_08 goldbach_chunk_09_09 goldbach_chunk_09_10 goldbach_chunk_09_11 goldbach_chunk_09_12 goldbach_chunk_09_13 goldbach_chunk_09_14 goldbach_chunk_09_15 goldbach_chunk_09_16
private theorem goldbach_block_10 : ∀ M, 18003 ≤ M → M ≤ 20002 → hasGoldbachMidpointExec M = true := range_block16 goldbach_chunk_10_01 goldbach_chunk_10_02 goldbach_chunk_10_03 goldbach_chunk_10_04 goldbach_chunk_10_05 goldbach_chunk_10_06 goldbach_chunk_10_07 goldbach_chunk_10_08 goldbach_chunk_10_09 goldbach_chunk_10_10 goldbach_chunk_10_11 goldbach_chunk_10_12 goldbach_chunk_10_13 goldbach_chunk_10_14 goldbach_chunk_10_15 goldbach_chunk_10_16
private theorem goldbach_block_11 : ∀ M, 20003 ≤ M → M ≤ 22002 → hasGoldbachMidpointExec M = true := range_block16 goldbach_chunk_11_01 goldbach_chunk_11_02 goldbach_chunk_11_03 goldbach_chunk_11_04 goldbach_chunk_11_05 goldbach_chunk_11_06 goldbach_chunk_11_07 goldbach_chunk_11_08 goldbach_chunk_11_09 goldbach_chunk_11_10 goldbach_chunk_11_11 goldbach_chunk_11_12 goldbach_chunk_11_13 goldbach_chunk_11_14 goldbach_chunk_11_15 goldbach_chunk_11_16
private theorem goldbach_block_12 : ∀ M, 22003 ≤ M → M ≤ 24002 → hasGoldbachMidpointExec M = true := range_block16 goldbach_chunk_12_01 goldbach_chunk_12_02 goldbach_chunk_12_03 goldbach_chunk_12_04 goldbach_chunk_12_05 goldbach_chunk_12_06 goldbach_chunk_12_07 goldbach_chunk_12_08 goldbach_chunk_12_09 goldbach_chunk_12_10 goldbach_chunk_12_11 goldbach_chunk_12_12 goldbach_chunk_12_13 goldbach_chunk_12_14 goldbach_chunk_12_15 goldbach_chunk_12_16
private theorem goldbach_block_13 : ∀ M, 24003 ≤ M → M ≤ 26002 → hasGoldbachMidpointExec M = true := range_block16 goldbach_chunk_13_01 goldbach_chunk_13_02 goldbach_chunk_13_03 goldbach_chunk_13_04 goldbach_chunk_13_05 goldbach_chunk_13_06 goldbach_chunk_13_07 goldbach_chunk_13_08 goldbach_chunk_13_09 goldbach_chunk_13_10 goldbach_chunk_13_11 goldbach_chunk_13_12 goldbach_chunk_13_13 goldbach_chunk_13_14 goldbach_chunk_13_15 goldbach_chunk_13_16
private theorem goldbach_block_14 : ∀ M, 26003 ≤ M → M ≤ 28002 → hasGoldbachMidpointExec M = true := range_block16 goldbach_chunk_14_01 goldbach_chunk_14_02 goldbach_chunk_14_03 goldbach_chunk_14_04 goldbach_chunk_14_05 goldbach_chunk_14_06 goldbach_chunk_14_07 goldbach_chunk_14_08 goldbach_chunk_14_09 goldbach_chunk_14_10 goldbach_chunk_14_11 goldbach_chunk_14_12 goldbach_chunk_14_13 goldbach_chunk_14_14 goldbach_chunk_14_15 goldbach_chunk_14_16
private theorem goldbach_block_15 : ∀ M, 28003 ≤ M → M ≤ 30030 → hasGoldbachMidpointExec M = true := range_exec_join (range_block16 goldbach_chunk_15_01 goldbach_chunk_15_02 goldbach_chunk_15_03 goldbach_chunk_15_04 goldbach_chunk_15_05 goldbach_chunk_15_06 goldbach_chunk_15_07 goldbach_chunk_15_08 goldbach_chunk_15_09 goldbach_chunk_15_10 goldbach_chunk_15_11 goldbach_chunk_15_12 goldbach_chunk_15_13 goldbach_chunk_15_14 goldbach_chunk_15_15 goldbach_chunk_15_16) (range_tree_sound goldbach_chunk_15_17)

/-- **Concrete `M = 30,026` Horizon Regression (`v1.7.0` Repair 4):**
    Certifies `60,052 = 29,759 + 30,293` (`Nonempty (GoldbachPrimePair (2 * 30026))`) while proving that
    **no** prime `q ∈ [30026, 30030]` has prime mirror `2 * 30026 - q` (`30,029` is the sole prime in `[30026, 30030]`
    and `60,052 - 30,029 = 30,023 = 7 * 4,289` is composite), proving `M_max = 30,030` requires `Q_max > 30,030`! -/
theorem regression_midpoint_30026_requires_prime_above_30030 :
    (isPrimeSqrtExec 29759 = true ∧ isPrimeSqrtExec 30293 = true ∧ 29759 + 30293 = 2 * 30026) ∧
    Nonempty (limits.PrimeToPrimeComplementRelationships.GoldbachPrimePair (2 * 30026)) ∧
    ∀ q ∈ Finset.Icc 30026 30030, ¬ (Nat.Prime q ∧ Nat.Prime (2 * 30026 - q)) := by
  have hp_lo_b : isPrimeSqrtExec 29759 = true := rfl
  have hp_hi_b : isPrimeSqrtExec 30293 = true := rfl
  have hp_lo : Nat.Prime 29759 := (isPrimeSqrtExec_eq_true_iff_prime 29759).mp hp_lo_b
  have hp_hi : Nat.Prime 30293 := (isPrimeSqrtExec_eq_true_iff_prime 30293).mp hp_hi_b
  refine ⟨⟨hp_lo_b, hp_hi_b, rfl⟩,
    ⟨{ p₁ := 29759, p₂ := 30293, hp₁ := hp_lo, hp₂ := hp_hi, h_le := by norm_num, h_sum := rfl }⟩, ?_⟩
  intro q hq hboth
  obtain ⟨hq_lo, hq_hi⟩ := Finset.mem_Icc.mp hq
  rcases eq_or_lt_of_le hq_lo with rfl | g0
  · have hf : isPrimeSqrtExec 30026 = false := rfl
    exact Bool.false_ne_true (hf.symm.trans ((isPrimeSqrtExec_eq_true_iff_prime 30026).mpr hboth.1))
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt g0) with rfl | g1
    · have hf : isPrimeSqrtExec 30027 = false := rfl
      exact Bool.false_ne_true (hf.symm.trans ((isPrimeSqrtExec_eq_true_iff_prime 30027).mpr hboth.1))
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt g1) with rfl | g2
      · have hf : isPrimeSqrtExec 30028 = false := rfl
        exact Bool.false_ne_true (hf.symm.trans ((isPrimeSqrtExec_eq_true_iff_prime 30028).mpr hboth.1))
      · rcases eq_or_lt_of_le (Nat.succ_le_of_lt g2) with rfl | g3
        · have hf : isPrimeSqrtExec (2 * 30026 - 30029) = false := rfl
          exact Bool.false_ne_true
            (hf.symm.trans ((isPrimeSqrtExec_eq_true_iff_prime (2 * 30026 - 30029)).mpr hboth.2))
        · have hq_eq : q = 30030 := by linarith
          subst hq_eq
          have hf : isPrimeSqrtExec 30030 = false := rfl
          exact Bool.false_ne_true (hf.symm.trans ((isPrimeSqrtExec_eq_true_iff_prime 30030).mpr hboth.1))

theorem constructive_small_prefix_goldbach_closure {M : ℕ}
    (hM_lo : 3 ≤ M) (hM_hi : M ≤ 30030) :
    Nonempty (limits.PrimeToPrimeComplementRelationships.GoldbachPrimePair (2 * M)) := by
  apply hasGoldbachMidpointExec_sound
  rcases le_or_gt M 16002 with h_low | h_high
  · rcases le_or_gt M 8002 with h_ll | h_lh
    · rcases le_or_gt M 4002 with h12 | h34
      · rcases le_or_gt M 2002 with h1 | h2
        · exact goldbach_block_01 M hM_lo h1
        · exact goldbach_block_02 M (Nat.succ_le_of_lt h2) h12
      · rcases le_or_gt M 6002 with h3 | h4
        · exact goldbach_block_03 M (Nat.succ_le_of_lt h34) h3
        · exact goldbach_block_04 M (Nat.succ_le_of_lt h4) h_ll
    · rcases le_or_gt M 12002 with h56 | h78
      · rcases le_or_gt M 10002 with h5 | h6
        · exact goldbach_block_05 M (Nat.succ_le_of_lt h_lh) h5
        · exact goldbach_block_06 M (Nat.succ_le_of_lt h6) h56
      · rcases le_or_gt M 14002 with h7 | h8
        · exact goldbach_block_07 M (Nat.succ_le_of_lt h78) h7
        · exact goldbach_block_08 M (Nat.succ_le_of_lt h8) h_low
  · rcases le_or_gt M 24002 with h_hl | h_hh
    · rcases le_or_gt M 20002 with h9_10 | h11_12
      · rcases le_or_gt M 18002 with h9 | h10
        · exact goldbach_block_09 M (Nat.succ_le_of_lt h_high) h9
        · exact goldbach_block_10 M (Nat.succ_le_of_lt h10) h9_10
      · rcases le_or_gt M 22002 with h11 | h12
        · exact goldbach_block_11 M (Nat.succ_le_of_lt h11_12) h11
        · exact goldbach_block_12 M (Nat.succ_le_of_lt h12) h_hl
    · rcases le_or_gt M 28002 with h13_14 | h15
      · rcases le_or_gt M 26002 with h13 | h14
        · exact goldbach_block_13 M (Nat.succ_le_of_lt h_hh) h13
        · exact goldbach_block_14 M (Nat.succ_le_of_lt h14) h13_14
      · exact goldbach_block_15 M (Nat.succ_le_of_lt h15) hM_hi

end
end ExactFlickerTheorem.Goldbach.OtherLocalLawsAndLimits
