module

public import FlickerWaveform.Evolution.LucasLimiters
public import FlickerWaveform.Evolution.PseudoLucasLimiters
public import FlickerWaveform.VariableAnchor

set_option autoImplicit false

namespace ExactFlickerTheorem.FlickerWaveform.Evolution.PnPlusOneFlickerEvolution

@[expose] public section

/-- Stage transition package advancing Lighthouse `W_n = P_n#` to `W_{n+1} = p_{n+1} * P_n#`:
    replicates `U_{W_n}` `p_{n+1}` times, deletes the single modular-inverse struck copy `j_q(a) = (-a * W_n^{-1}) mod q`,
    and shifts the unobstructed pure-`P_A` square-frontier window from `p_{n+1}^2` to `p_{n+2}^2` (`IdeasConvoContinued.pdf` p. 29). -/
structure PnPlusOneEvolutionStep where
  W_n : ℕ
  p_next : ℕ
  p_after : ℕ
  hW_pos : 2 ≤ W_n
  hp_next : Nat.Prime p_next
  hp_after : Nat.Prime p_after
  h_not_dvd : ¬ (p_next ∣ W_n)
  h_primes_lt : ∀ q : ℕ, Nat.Prime q → q ∣ W_n → q < p_next
  h_lt : p_next < p_after
  h_adj : ∀ m : ℕ, p_next < m → m < p_after → ¬ Nat.Prime m

/-- Unique struck copy index `j_q(W_n, a) ∈ [0, q)` such that `q ∣ (a + j_q * W_n)` (`IdeasConvoContinued.pdf` pp. 29–30). -/
def uniqueStruckCopyIndex (W_n q a : ℕ) : ℕ :=
  PrimeFlicker_Definitions.clockPhaseNat W_n q (a : ℤ)

/-- **`P(n+1)` Version 12A: Complete Active External-Prime Set `A(N, m) = {r > N prime : r^2 ≤ m}`:** -/
def activeExternalPrimes (N m : ℕ) : Finset ℕ :=
  ((Finset.Icc (N + 1) (Topologies.Domains.NaturalNumbers.isqrtExec m)).filter Nat.Prime)

/-- **`P(n+1)` Version 9: Multi-Prime Return Distance `H_m = ∏_{q ∈ qs} q` (`11, 143, 2431` for `[11], [11,13], [11,13,17]`):** -/
def multiPrimeReturnDistance (qs : List ℕ) : ℕ := qs.prod

/-- **`P_n+1` Part II Version 9 (`Step24`): Transported-Radius Flicker Strike Roots on `M_t = M₀ + t * W_n`:** -/
def lowerFlickerRoot {R : Type*} [CommRing R] (M₀ r invW : R) : R := (r - M₀) * invW
def upperFlickerRoot {R : Type*} [CommRing R] (M₀ r invW : R) : R := (-r - M₀) * invW

/-- **`P(n+1)` Version 10 (`Step228`): Bilateral `P_{n+1}`-Promoted Coset & Clipped Two-Rail Track:** -/
def pn1BilateralClockCoset (C : Finset ℕ) (A E m : ℕ) : Finset ℕ :=
  PrefixCoset_Definition.promotedCosetFromTracks C A (fun a =>
    Finset.range m \
      {PrimeFlicker_Definitions.clockPhaseNat A m (a : ℤ),
       PrimeFlicker_Definitions.clockPhaseNat A m ((a : ℤ) - (E : ℤ))})

def clippedBilateralClockTrack (A m : ℕ) (a E : ℤ) (t_0 J : ℕ) : Finset ℕ :=
  (Finset.Ico t_0 (t_0 + J)).filter (fun (t : ℕ) =>
    ¬ ((m : ℤ) ∣ (A : ℤ) * (t : ℤ) + a) ∧ ¬ ((m : ℤ) ∣ (A : ℤ) * (t : ℤ) + a - E))

private theorem coprime_dvd_wave_iff_mod_eq_phase {A m t : ℕ} (u : ℤ)
    (hm : 0 < m) (hcop : Nat.Coprime A m) :
    ((m : ℤ) ∣ (A : ℤ) * (t : ℤ) + u) ↔
      t % m = PrimeFlicker_Definitions.clockPhaseNat A m u := by
  have hT : PrimeFlicker_Definitions.clockPeriod A m = m := by
    unfold PrimeFlicker_Definitions.clockPeriod
    rw [hcop.gcd_eq_one, Nat.div_one]
  obtain ⟨hlo, hhi⟩ := PrimeFlicker_Definitions.clockPhaseInt_bounds (A := A) u hm
  have hcast : (PrimeFlicker_Definitions.clockPhaseNat A m u : ℤ) =
      PrimeFlicker_Definitions.clockPhaseInt A m u := Int.toNat_of_nonneg hlo
  rw [PrimeFlicker_Definitions.dvd_wave_iff_clock (t : ℤ) u hm, hcop.gcd_eq_one, hT]
  rw [hT] at hhi
  simp only [Nat.cast_one, one_dvd, true_and]
  change (t : ℤ) % (m : ℤ) = PrimeFlicker_Definitions.clockPhaseInt A m u % (m : ℤ) ↔ _
  rw [Int.emod_eq_of_lt hlo hhi, ← hcast]
  exact ⟨fun h => by exact_mod_cast h, fun h => by exact_mod_cast h⟩

theorem pnPlusOne_unique_struck_copy_iff (E : PnPlusOneEvolutionStep) {a j : ℕ}
    (ha : a ∈ Topologies.ModularTopologies.unitResidueFinset E.W_n)
    (hj : j < E.p_next) :
    (a + j * E.W_n) ∈ Topologies.ModularTopologies.unitResidueFinset (E.p_next * E.W_n) ↔
      j ≠ uniqueStruckCopyIndex E.W_n E.p_next a := by
  unfold Topologies.ModularTopologies.unitResidueFinset at ha ⊢
  obtain ⟨ha_lt_mem, ha_cop⟩ := Finset.mem_filter.mp ha
  have ha_lt : a < E.W_n := Finset.mem_range.mp ha_lt_mem
  have hlt_mul : a + j * E.W_n < E.p_next * E.W_n := by
    have hj1 : j + 1 ≤ E.p_next := Nat.succ_le_of_lt hj
    calc
      a + j * E.W_n < E.W_n + j * E.W_n := Nat.add_lt_add_right ha_lt _
      _ = (j + 1) * E.W_n := by ring
      _ ≤ E.p_next * E.W_n := Nat.mul_le_mul_right E.W_n hj1
  have hcop_W : Nat.Coprime (a + j * E.W_n) E.W_n :=
    (PrefixCoset_Definition.coprime_add_mul_self a j E.W_n).mpr ha_cop
  have hcop_W_p : Nat.Coprime E.W_n E.p_next :=
    (E.hp_next.coprime_iff_not_dvd.mpr E.h_not_dvd).symm
  rw [Finset.mem_filter]
  refine ⟨fun ⟨_, hcop_prod⟩ => ?_, fun hne => ⟨Finset.mem_range.mpr hlt_mul, ?_⟩⟩
  · obtain ⟨hcop_p, _⟩ := Nat.coprime_mul_iff_right.mp hcop_prod
    have hnot_dvd : ¬ (E.p_next ∣ a + j * E.W_n) :=
      E.hp_next.coprime_iff_not_dvd.mp hcop_p.symm
    intro hj_eq
    apply hnot_dvd
    rw [← Int.natCast_dvd_natCast]
    have hrew : ((a + j * E.W_n : ℕ) : ℤ) = (E.W_n : ℤ) * (j : ℤ) + (a : ℤ) := by
      push_cast; ring
    rw [hrew, coprime_dvd_wave_iff_mod_eq_phase (a : ℤ) E.hp_next.pos hcop_W_p,
      Nat.mod_eq_of_lt hj]
    exact hj_eq
  · apply Nat.coprime_mul_iff_right.mpr
    refine ⟨?_, hcop_W⟩
    rw [Nat.coprime_comm, E.hp_next.coprime_iff_not_dvd]
    intro hdvd
    apply hne
    have hdvd_Z : (E.p_next : ℤ) ∣ (E.W_n : ℤ) * (j : ℤ) + (a : ℤ) := by
      have hrew : (E.W_n : ℤ) * (j : ℤ) + (a : ℤ) = ((a + j * E.W_n : ℕ) : ℤ) := by
        push_cast; ring
      rw [hrew]
      exact Int.natCast_dvd_natCast.mpr hdvd
    have hmod := (coprime_dvd_wave_iff_mod_eq_phase (a : ℤ) E.hp_next.pos hcop_W_p).mp hdvd_Z
    rw [Nat.mod_eq_of_lt hj] at hmod
    exact hmod

theorem pnPlusOne_survivor_card_evolution (E : PnPlusOneEvolutionStep) :
    (Topologies.ModularTopologies.unitResidueFinset (E.p_next * E.W_n)).card =
      (E.p_next - 1) * (Topologies.ModularTopologies.unitResidueFinset E.W_n).card :=
  PrefixCoset_Definition.card_prefixSurvivors_mul_prime (by linarith [E.hW_pos]) E.hp_next E.h_not_dvd

theorem pnPlusOne_square_onset_lucas_jump (E : PnPlusOneEvolutionStep) :
    E.p_after * E.p_after - E.p_next * E.p_next =
      (E.p_after - E.p_next) * (E.p_next + E.p_after) := by
  have hle : E.p_next ≤ E.p_after := le_of_lt E.h_lt
  conv_lhs => rw [← Nat.add_sub_of_le hle]
  rw [LucasLimiters.add_sq_sub_sq_eq_mul, Nat.add_sub_of_le hle]

/-- **`P(n+1)` Versions 5 & 12A (`Step35.next_prime_sq_window_coprime_iff_prime`):**
    Across `p < m < q * q`, `Nat.Coprime m W_n ↔ Nat.Prime m`, and every non-unit survivor in `U_{p_{n+1} * W_n}`
    below `p_{n+2}^2` is unconditionally in `UnifiedPrimeCarrier`! -/
theorem pnPlusOne_square_frontier_certifies_primes
    (E : PnPlusOneEvolutionStep)
    (h_all_le : ∀ q : ℕ, Nat.Prime q → q ≤ E.p_next → q ∣ (E.p_next * E.W_n))
    {u : ℕ} (hu_mem : u ∈ Topologies.ModularTopologies.unitResidueFinset (E.p_next * E.W_n))
    (hu2 : 2 ≤ u) (hu_sq : u < E.p_after * E.p_after) :
    u ∈ PrimePulseGenerator.FTDMPrimeSourceGenerator.UnifiedPrimeCarrier := by
  change Nat.Prime u
  obtain ⟨_, hu_cop⟩ := Finset.mem_filter.mp hu_mem
  by_contra hnot_pr
  set r := u.minFac
  have hr_pr : Nat.Prime r := Nat.minFac_prime (by linarith [hu2])
  have hr_sq : r * r ≤ u := by
    set k := u / r
    have hmul : r * k = u := Nat.mul_div_cancel' (Nat.minFac_dvd u)
    have hk2 : 2 ≤ k := by
      have hk1 : 1 ≤ k := by
        by_contra h0
        rw [Nat.eq_zero_of_not_pos h0, mul_zero] at hmul
        linarith [hu2, hmul]
      rcases eq_or_lt_of_le hk1 with h1k | hgt
      · rw [← h1k, mul_one] at hmul; exact absurd (hmul ▸ hr_pr) hnot_pr
      · exact Nat.succ_le_of_lt hgt
    have hr_le_k : r ≤ k := by
      have hkm_pr : Nat.Prime k.minFac := Nat.minFac_prime (by linarith [hk2])
      have hkm_dvd_u : k.minFac ∣ u := dvd_trans (Nat.minFac_dvd k) ⟨r, by linarith [hmul]⟩
      exact (Nat.minFac_le_of_dvd hkm_pr.two_le hkm_dvd_u).trans (Nat.minFac_le (by linarith [hk2]))
    calc
      r * r ≤ r * k := Nat.mul_le_mul_left r hr_le_k
      _ = u := hmul
  have hr_gt_next : E.p_next < r := by
    by_contra hle
    have hd_W := h_all_le r hr_pr (Nat.le_of_not_gt hle)
    have hd_gcd := Nat.dvd_gcd (Nat.minFac_dvd u) hd_W
    rw [hu_cop.gcd_eq_one] at hd_gcd
    exact hr_pr.not_dvd_one hd_gcd
  have hr_ge_after : E.p_after ≤ r := by
    by_contra hlt
    exact E.h_adj r hr_gt_next (Nat.lt_of_not_ge hlt) hr_pr
  have hsq_ge : E.p_after * E.p_after ≤ r * r := Nat.mul_le_mul hr_ge_after hr_ge_after
  linarith [hu_sq, hr_sq, hsq_ge]

theorem pnPlusOne_first_nonUnit_survivor_is_p_after
    (E : PnPlusOneEvolutionStep)
    (h_all_le : ∀ q : ℕ, Nat.Prime q → q ≤ E.p_next → q ∣ (E.p_next * E.W_n))
    (h_lt_W : E.p_after < E.p_next * E.W_n) :
    E.p_after ∈ Topologies.ModularTopologies.unitResidueFinset (E.p_next * E.W_n) ∧
    ∀ m ∈ Topologies.ModularTopologies.unitResidueFinset (E.p_next * E.W_n), 2 ≤ m → E.p_after ≤ m := by
  refine ⟨?_, ?_⟩
  · unfold Topologies.ModularTopologies.unitResidueFinset
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h_lt_W, ?_⟩
    rw [E.hp_after.coprime_iff_not_dvd]
    intro hdvd
    rcases E.hp_after.dvd_mul.mp hdvd with hd_next | hd_W
    · have heq := (Nat.prime_dvd_prime_iff_eq E.hp_after E.hp_next).mp hd_next
      linarith [heq, E.h_lt]
    · have hlt := E.h_primes_lt E.p_after E.hp_after hd_W
      linarith [hlt, E.h_lt]
  · intro m hm_mem hm2
    by_contra hlt_after
    have hm_lt : m < E.p_after := Nat.lt_of_not_ge hlt_after
    have hm_sq : m < E.p_after * E.p_after := by
      have ha2 : 2 ≤ E.p_after := E.hp_after.two_le
      calc
        m < E.p_after := hm_lt
        _ = 1 * E.p_after := (one_mul _).symm
        _ ≤ E.p_after * E.p_after := Nat.mul_le_mul_right E.p_after (by linarith [ha2])
    have hm_pr : Nat.Prime m :=
      pnPlusOne_square_frontier_certifies_primes E h_all_le hm_mem hm2 hm_sq
    rcases le_or_gt m E.p_next with hm_le | hm_gt
    · obtain ⟨_, hm_cop⟩ := Finset.mem_filter.mp hm_mem
      have hd_W := h_all_le m hm_pr hm_le
      have hd_gcd := Nat.dvd_gcd (dvd_refl m) hd_W
      rw [hm_cop.gcd_eq_one] at hd_gcd
      exact hm_pr.not_dvd_one hd_gcd
    · exact E.h_adj m hm_gt hm_lt hm_pr

private theorem nextPrime_minFac_eq_of_dvd {N A W q Y u : ℕ}
    (hWA : W ∣ A) (hu_cop : Nat.Coprime u W)
    (h_base : ∀ r : ℕ, Nat.Prime r → r ≤ N → r ∣ W)
    (hq_next : PrimePulseGenerator.FactorialPrimorialGeneratorSource.IsNextPrimeAboveCutoff N q)
    (hpos : 1 < Y * A + u) (hdvd : q ∣ Y * A + u) :
    (Y * A + u).minFac = q := by
  obtain ⟨hq_pr, _, hq_adj⟩ := hq_next
  set r := (Y * A + u).minFac
  have hr_pr : Nat.Prime r := Nat.minFac_prime (by linarith [hpos])
  have hr_le_q : r ≤ q := Nat.minFac_le_of_dvd hq_pr.two_le hdvd
  have hr_gt_N : N < r := by
    by_contra hle
    have hr_W : r ∣ W := h_base r hr_pr (Nat.le_of_not_gt hle)
    have hr_YA : r ∣ Y * A := dvd_mul_of_dvd_right (dvd_trans hr_W hWA) Y
    have hr_u : r ∣ u := (Nat.dvd_add_right hr_YA).mp (Nat.minFac_dvd (Y * A + u))
    have hd_gcd := Nat.dvd_gcd hr_u hr_W
    rw [hu_cop.gcd_eq_one] at hd_gcd
    exact hr_pr.not_dvd_one hd_gcd
  rcases lt_or_eq_of_le hr_le_q with hlt | heq
  · exact absurd hr_pr (hq_adj r hr_gt_N hlt)
  · exact heq

/-- **`P(n+1)` Versions 6 & 7 (`Step35.factorial_nextPrime_first_owner` — Full-Slot Wave Clock & Exact First-Owner Law):** -/
theorem fullSlot_wave_clock_and_nextPrime_first_owner
    {N A W q X k u : ℕ}
    (hWA : W ∣ A) (hA_cop : Nat.Coprime A q) (hu_cop : Nat.Coprime u W)
    (h_base : ∀ r : ℕ, Nat.Prime r → r ≤ N → r ∣ W)
    (hq_next : PrimePulseGenerator.FactorialPrimorialGeneratorSource.IsNextPrimeAboveCutoff N q) :
    (q ∣ (X * A + u) ↔ X % q = PrimeFlicker_Definitions.clockPhaseNat A q (u : ℤ)) ∧
    (q ∣ ((X + k * q) * A + u) ↔ q ∣ (X * A + u)) ∧
    (1 < X * A + u → q ∣ (X * A + u) →
      (X * A + u).minFac = q ∧ (q < X * A + u → ¬ Nat.Prime (X * A + u))) ∧
    PrimeFlicker_Definitions.clockPhaseNat 120 7 1 = 6 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← Int.natCast_dvd_natCast]
    have hrew : ((X * A + u : ℕ) : ℤ) = (A : ℤ) * (X : ℤ) + (u : ℤ) := by push_cast; ring
    rw [hrew]
    exact coprime_dvd_wave_iff_mod_eq_phase (u : ℤ) hq_next.1.pos hA_cop
  · have hrew : (X + k * q) * A + u = (X * A + u) + (k * A) * q := by ring
    rw [hrew, Nat.dvd_add_left (dvd_mul_left q (k * A))]
  · intro hgt1 hdvd
    have hm := nextPrime_minFac_eq_of_dvd hWA hu_cop h_base hq_next hgt1 hdvd
    refine ⟨hm, fun hlt hpr => ?_⟩
    rcases hpr.eq_one_or_self_of_dvd q hdvd with hq1 | hqM
    · linarith [hq1, hq_next.1.two_le]
    · linarith [hlt, hqM]
  · have hmod := (coprime_dvd_wave_iff_mod_eq_phase (A := 120) (m := 7) (t := 6) 1
      (by norm_num) (by norm_num)).mp ⟨103, by norm_num⟩
    have h6 : 6 % 7 = 6 := by norm_num
    exact (h6 ▸ hmod).symm

/-- **`P(n+1)` Versions 12B & 12C / Part II Version 10 (`Step35.pure_exponent_physical_placement` & Cofactor Shift):** -/
theorem higher_power_clock_placement_and_species_cofactor_shift
    {A W q e X k u : ℕ}
    (hq : Nat.Prime q) (he1 : 1 ≤ e) (hWA : W ∣ A)
    (hA_cop : Nat.Coprime A q) (hqW_cop : Nat.Coprime q W) :
    (q ^ e ∣ (X * A + u) ↔
      X % (q ^ e) = PrimeFlicker_Definitions.clockPhaseNat A (q ^ e) (u : ℤ)) ∧
    (q ^ e / A) * A + (q ^ e % A) = q ^ e ∧
    Nat.Coprime (q ^ e % A) W ∧
    ((q ^ e / A) + k * q) * A + (q ^ e % A) = q * (q ^ (e - 1) + k * A) := by
  have hdm : (q ^ e / A) * A + (q ^ e % A) = q ^ e := by
    rw [mul_comm]
    exact Nat.div_add_mod (q ^ e) A
  refine ⟨?_, hdm, ?_, ?_⟩
  · rw [← Int.natCast_dvd_natCast]
    have hrew : ((X * A + u : ℕ) : ℤ) = (A : ℤ) * (X : ℤ) + (u : ℤ) := by push_cast; ring
    rw [hrew]
    exact coprime_dvd_wave_iff_mod_eq_phase (u : ℤ) (pow_pos hq.pos e) (hA_cop.pow_right e)
  · obtain ⟨c, hc⟩ := hWA
    have hqe_rew : q ^ e = (q ^ e % A) + ((q ^ e / A) * c) * W := by
      calc
        q ^ e = (q ^ e / A) * A + (q ^ e % A) := hdm.symm
        _ = (q ^ e % A) + ((q ^ e / A) * c) * W := by rw [hc]; ring
    exact (PrefixCoset_Definition.coprime_add_mul_self (q ^ e % A) ((q ^ e / A) * c) W).mp
      (hqe_rew ▸ hqW_cop.pow_left e)
  · have hqe : q ^ e = q * q ^ (e - 1) := by
      conv_lhs => rw [(Nat.sub_add_cancel he1).symm]
      exact pow_succ' q (e - 1)
    calc
      ((q ^ e / A) + k * q) * A + (q ^ e % A)
          = ((q ^ e / A) * A + (q ^ e % A)) + k * q * A := by ring
      _ = q ^ e + k * q * A := by rw [hdm]
      _ = q * (q ^ (e - 1) + k * A) := by rw [hqe]; ring

private theorem mem_dvd_list_prod {x : ℕ} {qs : List ℕ} (hx : x ∈ qs) : x ∣ qs.prod := by
  induction qs with
  | nil => simp at hx
  | cons hd tl ih =>
    rcases List.mem_cons.mp hx with rfl | htl
    · exact dvd_mul_right x tl.prod
    · exact dvd_mul_of_dvd_right (ih htl) hd

/-- **`P(n+1)` Versions 9 & 15 (Multi-Prime Return Hierarchy `H_m` & Aligned-Phase Residual Higher-Owner Separation):** -/
theorem multiPrime_return_and_aligned_residual_separation
    (qs : List ℕ) {N A W q X u : ℕ}
    (hWA : W ∣ A) (hu_cop : Nat.Coprime u W)
    (h_base : ∀ r : ℕ, Nat.Prime r → r ≤ N → r ∣ W)
    (hq_next : PrimePulseGenerator.FactorialPrimorialGeneratorSource.IsNextPrimeAboveCutoff N q)
    (hq_gt : q < X * A + u) :
    (∀ q_i ∈ qs, ((X + multiPrimeReturnDistance qs) * A + u) % q_i = (X * A + u) % q_i) ∧
    multiPrimeReturnDistance [11, 13] = 143 ∧
    multiPrimeReturnDistance [11, 13, 17] = 2431 ∧
    (((X * A + u).minFac = q) ↔ (((X + q) * A + u).minFac = q)) := by
  refine ⟨?_, rfl, rfl, ?_⟩
  · intro q_i hqi
    obtain ⟨d, hd⟩ := mem_dvd_list_prod hqi
    unfold multiPrimeReturnDistance
    rw [hd, show (X + q_i * d) * A + u = (X * A + u) + (d * A) * q_i by ring,
      Nat.add_mul_mod_self_right]
  · have hq2 : 2 ≤ q := hq_next.1.two_le
    have hm1_gt1 : 1 < X * A + u := by linarith [hq2, hq_gt]
    have hm2_gt1 : 1 < (X + q) * A + u := by
      have hle_m : X * A + u ≤ (X + q) * A + u :=
        Nat.add_le_add_right (Nat.mul_le_mul_right A (Nat.le_add_right X q)) u
      linarith [hm1_gt1, hle_m]
    have hiff1 : (X * A + u).minFac = q ↔ q ∣ X * A + u :=
      ⟨fun h => by have hd := Nat.minFac_dvd (X * A + u); rwa [h] at hd,
       nextPrime_minFac_eq_of_dvd hWA hu_cop h_base hq_next hm1_gt1⟩
    have hiff2 : ((X + q) * A + u).minFac = q ↔ q ∣ (X + q) * A + u :=
      ⟨fun h => by have hd := Nat.minFac_dvd ((X + q) * A + u); rwa [h] at hd,
       nextPrime_minFac_eq_of_dvd hWA hu_cop h_base hq_next hm2_gt1⟩
    rw [hiff1, hiff2, show (X + q) * A + u = (X * A + u) + A * q by ring,
      Nat.dvd_add_left (dvd_mul_left q A)]

private theorem promotedCosetFromTracks_card {C : Finset ℕ} {A : ℕ} (S : ℕ → Finset ℕ)
    (hA : 0 < A) (hC : C ⊆ Finset.range A) :
    (PrefixCoset_Definition.promotedCosetFromTracks C A S).card = ∑ a ∈ C, (S a).card := by
  unfold PrefixCoset_Definition.promotedCosetFromTracks
  rw [Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun a _ => ?_
    unfold PrefixCoset_Definition.liftSlotTrack
    apply Finset.card_image_of_injOn
    intro j₁ _ j₂ _ heq
    exact Nat.mul_right_cancel hA (Nat.add_right_cancel heq)
  · intro a₁ ha₁ a₂ ha₂ hne
    apply Finset.disjoint_left.mpr
    intro x hx₁ hx₂
    unfold PrefixCoset_Definition.liftSlotTrack at hx₁ hx₂
    obtain ⟨j₁, _, rfl⟩ := Finset.mem_image.mp hx₁
    obtain ⟨j₂, _, heq⟩ := Finset.mem_image.mp hx₂
    have ha₁_lt : a₁ < A := Finset.mem_range.mp (hC ha₁)
    have ha₂_lt : a₂ < A := Finset.mem_range.mp (hC ha₂)
    have hm := congrArg (· % A) heq
    rw [Nat.add_comm (j₂ * A) a₂, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ha₂_lt,
      Nat.add_comm (j₁ * A) a₁, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ha₁_lt] at hm
    exact hne hm.symm

private theorem card_ico_add (t_0 J : ℕ) : (Finset.Ico t_0 (t_0 + J)).card = J := by
  calc
    (Finset.Ico t_0 (t_0 + J)).card = (Finset.range J).card := by
      symm
      apply Finset.card_bij (fun k _ => t_0 + k)
      · intro k hk
        exact Finset.mem_Ico.mpr ⟨Nat.le_add_right t_0 k,
          Nat.add_lt_add_left (Finset.mem_range.mp hk) t_0⟩
      · intro k₁ _ k₂ _ h
        exact Nat.add_left_cancel h
      · intro t ht
        obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp ht
        refine ⟨t - t_0, Finset.mem_range.mpr ?_, Nat.add_sub_of_le hlo⟩
        have hsub := Nat.add_sub_of_le hlo
        linarith [hhi, hsub]
    _ = J := Finset.card_range J

/-- **`P_n+1` Part II Versions 6 & 9 (`Step24` & `Step228` — Transported Flicker Roots & Bilateral Clipped/Full Continuance):** -/
theorem transported_flicker_roots_and_bilateral_pn1_continuance
    {R : Type*} [CommRing R] {A E q t_0 J : ℕ} {M₀ r Δr invW : R} {C : Finset ℕ} (a : ℤ)
    (hA : 0 < A) (hq3 : 3 ≤ q) (hCop : Nat.Coprime A q) (hC : C ⊆ Finset.range A) :
    lowerFlickerRoot M₀ (r + Δr) invW - lowerFlickerRoot M₀ r invW = Δr * invW ∧
    upperFlickerRoot M₀ (r + Δr) invW - upperFlickerRoot M₀ r invW = -Δr * invW ∧
    lowerFlickerRoot M₀ r invW + upperFlickerRoot M₀ r invW = -2 * M₀ * invW ∧
    (pn1BilateralClockCoset C A E q).card = C.card * (q - if q ∣ E then 1 else 2) ∧
    (clippedBilateralClockTrack A q a (E : ℤ) t_0 J).card =
      J - (if (q : ℤ) ∣ (E : ℤ) then
             PrimeFlicker_Definitions.shiftedClockCountNat A q t_0 J a
           else
             PrimeFlicker_Definitions.shiftedClockCountNat A q t_0 J a +
             PrimeFlicker_Definitions.shiftedClockCountNat A q t_0 J (a - (E : ℤ))) := by
  have hq_pos : 0 < q := by linarith [hq3]
  have hT : PrimeFlicker_Definitions.clockPeriod A q = q := by
    unfold PrimeFlicker_Definitions.clockPeriod
    rw [hCop.gcd_eq_one, Nat.div_one]
  refine ⟨by unfold lowerFlickerRoot; ring, by unfold upperFlickerRoot; ring,
    by unfold lowerFlickerRoot upperFlickerRoot; ring, ?_, ?_⟩
  · unfold pn1BilateralClockCoset
    rw [promotedCosetFromTracks_card _ hA hC]
    calc
      (∑ x ∈ C,
        (Finset.range q \
          {PrimeFlicker_Definitions.clockPhaseNat A q (x : ℤ),
           PrimeFlicker_Definitions.clockPhaseNat A q ((x : ℤ) - (E : ℤ))}).card)
          = ∑ _x ∈ C, (q - if q ∣ E then 1 else 2) := by
            refine Finset.sum_congr rfl fun x _ => ?_
            set l := PrimeFlicker_Definitions.clockPhaseNat A q (x : ℤ)
            set u := PrimeFlicker_Definitions.clockPhaseNat A q ((x : ℤ) - (E : ℤ))
            have hl_lt : l < q := hT ▸ PrimeFlicker_Definitions.clockPhaseNat_lt_period (x : ℤ) hq_pos
            have hu_lt : u < q :=
              hT ▸ PrimeFlicker_Definitions.clockPhaseNat_lt_period ((x : ℤ) - (E : ℤ)) hq_pos
            have hsub_rng : ({l, u} : Finset ℕ) ⊆ Finset.range q := by
              intro j hj
              rcases Finset.mem_insert.mp hj with rfl | hj1
              · exact Finset.mem_range.mpr hl_lt
              · rw [Finset.mem_singleton.mp hj1]
                exact Finset.mem_range.mpr hu_lt
            have hl_hit : (q : ℤ) ∣ (A : ℤ) * (l : ℤ) + (x : ℤ) :=
              (coprime_dvd_wave_iff_mod_eq_phase (x : ℤ) hq_pos hCop).mpr (Nat.mod_eq_of_lt hl_lt)
            have heq_iff : l = u ↔ q ∣ E := by
              rw [← Int.natCast_dvd_natCast]
              have hu_hit_iff : l = u ↔ (q : ℤ) ∣ (A : ℤ) * (l : ℤ) + ((x : ℤ) - (E : ℤ)) := by
                rw [coprime_dvd_wave_iff_mod_eq_phase ((x : ℤ) - (E : ℤ)) hq_pos hCop,
                  Nat.mod_eq_of_lt hl_lt]
              rw [hu_hit_iff]
              constructor
              · intro hup
                have hdiff := Int.dvd_sub hl_hit hup
                have hrew : ((A : ℤ) * (l : ℤ) + (x : ℤ)) -
                    ((A : ℤ) * (l : ℤ) + ((x : ℤ) - (E : ℤ))) = (E : ℤ) := by ring
                exact hrew ▸ hdiff
              · intro hdE
                have hdiff := Int.dvd_sub hl_hit hdE
                have hrew : ((A : ℤ) * (l : ℤ) + (x : ℤ)) - (E : ℤ) =
                    (A : ℤ) * (l : ℤ) + ((x : ℤ) - (E : ℤ)) := by ring
                exact hrew ▸ hdiff
            rw [Finset.card_sdiff_of_subset hsub_rng, Finset.card_range]
            by_cases hd : q ∣ E
            · rw [heq_iff.mpr hd]
              simp [hd]
            · rw [Finset.card_pair (fun hlu => hd (heq_iff.mp hlu))]
              simp [hd]
      _ = C.card * (q - if q ∣ E then 1 else 2) := by rw [Finset.sum_const, smul_eq_mul]
  · set I := Finset.Ico t_0 (t_0 + J)
    set L := I.filter (fun (t : ℕ) => (q : ℤ) ∣ (A : ℤ) * (t : ℤ) + a)
    set U := I.filter (fun (t : ℕ) => (q : ℤ) ∣ (A : ℤ) * (t : ℤ) + (a - (E : ℤ)))
    have hL_card : L.card = PrimeFlicker_Definitions.shiftedClockCountNat A q t_0 J a :=
      (PrimeFlicker_Definitions.shiftedClockCountNat_eq_intFloor_and_card a hq_pos).2.symm
    have hU_card : U.card = PrimeFlicker_Definitions.shiftedClockCountNat A q t_0 J (a - (E : ℤ)) :=
      (PrimeFlicker_Definitions.shiftedClockCountNat_eq_intFloor_and_card (a - (E : ℤ)) hq_pos).2.symm
    have hsub : L ∪ U ⊆ I := Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have htrack_eq : clippedBilateralClockTrack A q a (E : ℤ) t_0 J = I \ (L ∪ U) := by
      ext t
      simp only [clippedBilateralClockTrack, I, L, U, Finset.mem_filter, Finset.mem_sdiff,
        Finset.mem_union, add_sub_assoc]
      tauto
    rw [htrack_eq, Finset.card_sdiff_of_subset hsub, card_ico_add t_0 J]
    by_cases hE : (q : ℤ) ∣ (E : ℤ)
    · have hUL : U = L := by
        ext t
        simp only [U, L, Finset.mem_filter]
        refine and_congr_right fun _ => ⟨fun hu => ?_, fun hl => ?_⟩
        · have hs := Int.dvd_add hu hE
          have hrew : (A : ℤ) * (t : ℤ) + (a - (E : ℤ)) + (E : ℤ) = (A : ℤ) * (t : ℤ) + a := by ring
          exact hrew ▸ hs
        · have hs := Int.dvd_sub hl hE
          have hrew : (A : ℤ) * (t : ℤ) + a - (E : ℤ) = (A : ℤ) * (t : ℤ) + (a - (E : ℤ)) := by ring
          exact hrew ▸ hs
      simp [hE, hUL, hL_card]
    · have hdisj : Disjoint L U := by
        apply Finset.disjoint_left.mpr
        intro t htL htU
        apply hE
        have hl := (Finset.mem_filter.mp htL).2
        have hu := (Finset.mem_filter.mp htU).2
        have hs := Int.dvd_sub hl hu
        have hrew : ((A : ℤ) * (t : ℤ) + a) - ((A : ℤ) * (t : ℤ) + (a - (E : ℤ))) = (E : ℤ) := by ring
        exact hrew ▸ hs
      simp [hE, Finset.card_union_of_disjoint hdisj, hL_card, hU_card]

end

end ExactFlickerTheorem.FlickerWaveform.Evolution.PnPlusOneFlickerEvolution
