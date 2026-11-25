module

public import Goldbach.CayleyTrianglesPyelotomy
public import LimitsAndBounds.Shield_AntiShield.ThreePrimeHorizonPincer

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.OtherLocalLawsAndLimits

@[expose] public section

/-- Pure `Bool` `6k ± 1` square-root divisor loop & $O(\sqrt{n})$ primality checker (`Step256a`, fuelled by `isqrtExec n / 6 + 2`, `0` `decide`). -/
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

/-- Pure `Bool` `6k ± 1` Goldbach witness scanner up to `d ≤ M` (`0` `decide`). -/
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

/-- Balanced binary-tree range verifier over `[lo, hi]` (`O(log(hi - lo))` stack depth, `0` `decide`). -/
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

section
set_option maxHeartbeats 800000

private theorem goldbach_chunk_01 : checkGoldbachRangeTree 11 3 2002 = true := rfl
private theorem goldbach_chunk_02 : checkGoldbachRangeTree 11 2003 4002 = true := rfl
private theorem goldbach_chunk_03 : checkGoldbachRangeTree 11 4003 6002 = true := rfl
private theorem goldbach_chunk_04 : checkGoldbachRangeTree 11 6003 8002 = true := rfl
private theorem goldbach_chunk_05 : checkGoldbachRangeTree 11 8003 10002 = true := rfl
private theorem goldbach_chunk_06 : checkGoldbachRangeTree 11 10003 12002 = true := rfl
private theorem goldbach_chunk_07 : checkGoldbachRangeTree 11 12003 14002 = true := rfl
private theorem goldbach_chunk_08 : checkGoldbachRangeTree 11 14003 16002 = true := rfl
private theorem goldbach_chunk_09 : checkGoldbachRangeTree 11 16003 18002 = true := rfl
private theorem goldbach_chunk_10 : checkGoldbachRangeTree 11 18003 20002 = true := rfl
private theorem goldbach_chunk_11 : checkGoldbachRangeTree 11 20003 22002 = true := rfl
private theorem goldbach_chunk_12 : checkGoldbachRangeTree 11 22003 24002 = true := rfl
private theorem goldbach_chunk_13 : checkGoldbachRangeTree 11 24003 26002 = true := rfl
private theorem goldbach_chunk_14 : checkGoldbachRangeTree 11 26003 28002 = true := rfl
private theorem goldbach_chunk_15 : checkGoldbachRangeTree 11 28003 30030 = true := rfl

end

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
        · exact checkGoldbachRangeTree_sound 11 3 2002 M goldbach_chunk_01 hM_lo h1
        · exact checkGoldbachRangeTree_sound 11 2003 4002 M goldbach_chunk_02 (Nat.succ_le_of_lt h2) h12
      · rcases le_or_gt M 6002 with h3 | h4
        · exact checkGoldbachRangeTree_sound 11 4003 6002 M goldbach_chunk_03 (Nat.succ_le_of_lt h34) h3
        · exact checkGoldbachRangeTree_sound 11 6003 8002 M goldbach_chunk_04 (Nat.succ_le_of_lt h4) h_ll
    · rcases le_or_gt M 12002 with h56 | h78
      · rcases le_or_gt M 10002 with h5 | h6
        · exact checkGoldbachRangeTree_sound 11 8003 10002 M goldbach_chunk_05 (Nat.succ_le_of_lt h_lh) h5
        · exact checkGoldbachRangeTree_sound 11 10003 12002 M goldbach_chunk_06 (Nat.succ_le_of_lt h6) h56
      · rcases le_or_gt M 14002 with h7 | h8
        · exact checkGoldbachRangeTree_sound 11 12003 14002 M goldbach_chunk_07 (Nat.succ_le_of_lt h78) h7
        · exact checkGoldbachRangeTree_sound 11 14003 16002 M goldbach_chunk_08 (Nat.succ_le_of_lt h8) h_low
  · rcases le_or_gt M 24002 with h_hl | h_hh
    · rcases le_or_gt M 20002 with h9_10 | h11_12
      · rcases le_or_gt M 18002 with h9 | h10
        · exact checkGoldbachRangeTree_sound 11 16003 18002 M goldbach_chunk_09 (Nat.succ_le_of_lt h_high) h9
        · exact checkGoldbachRangeTree_sound 11 18003 20002 M goldbach_chunk_10 (Nat.succ_le_of_lt h10) h9_10
      · rcases le_or_gt M 22002 with h11 | h12
        · exact checkGoldbachRangeTree_sound 11 20003 22002 M goldbach_chunk_11 (Nat.succ_le_of_lt h11_12) h11
        · exact checkGoldbachRangeTree_sound 11 22003 24002 M goldbach_chunk_12 (Nat.succ_le_of_lt h12) h_hl
    · rcases le_or_gt M 28002 with h13_14 | h15
      · rcases le_or_gt M 26002 with h13 | h14
        · exact checkGoldbachRangeTree_sound 11 24003 26002 M goldbach_chunk_13 (Nat.succ_le_of_lt h_hh) h13
        · exact checkGoldbachRangeTree_sound 11 26003 28002 M goldbach_chunk_14 (Nat.succ_le_of_lt h14) h13_14
      · exact checkGoldbachRangeTree_sound 11 28003 30030 M goldbach_chunk_15 (Nat.succ_le_of_lt h15) hM_hi

end
end ExactFlickerTheorem.Goldbach.OtherLocalLawsAndLimits
