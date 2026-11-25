module

public import Operations.MUR.MURVariableWindowRules
public import Topologies.PureBaseN

set_option autoImplicit false

namespace ExactFlickerTheorem.Operations.MUR.MURWaveSymmetricSumRules

@[expose] public section

attribute [local instance 10] Classical.propDecidable

def murSquaredHypotenuse (M r : ℕ) : ℕ := (M - r) ^ 2 + (M + r) ^ 2
def murEndpointTanThetaQ (M r : ℕ) : ℚ := ((M - r : ℕ) : ℚ) / ((M + r : ℕ) : ℚ)
def murRadiusTanPhiQ (M r : ℕ) : ℚ := (r : ℚ) / (M : ℚ)

/-- **Class 8 & Class 28 `ℤ`-Safe Parabola Secant & Master Endpoint Shear `(L', U') = (L + s, U + 2k - s)`:** -/
def parabolaEvalZ (E x : ℤ) : ℤ := E * x - x ^ 2

def generalEndpointShearDelta (L U k s : ℤ) : ℤ :=
  (L + s) * (U + 2 * k - s) - L * U

/-- **Class 24 Newly Admitted Lower-Window Entrant Radii under `M ↦ M + W` (`3 ≤ M + W - R ≤ 2 + W`):** -/
noncomputable def murStep2WEntrantRadii (M W z : ℕ) : Finset ℕ :=
  (MURminWindowRules.murProperScreenedRadii (M + W) z).filter (fun R => M - 2 ≤ R)

/-- **`TrackF_ES_SignedPhysicalContinuance` & `S14` Source-Retained Witness Gain / Loss / Entrant Sets:** -/
def murWitnessRadii (M : ℕ) : Finset ℕ :=
  (LimitsAndBounds.LPFownershipRules.midpointOddRadiusFinset M).filter
    (fun R => Nat.Prime (M - R) ∧ Nat.Prime (M + R))

def murLostWitnesses (M k : ℕ) : Finset ℕ :=
  (murWitnessRadii M).filter (fun R => R + k ∉ murWitnessRadii (M + k))

def murGainedCarriedWitnesses (M k : ℕ) : Finset ℕ :=
  ((LimitsAndBounds.LPFownershipRules.midpointOddRadiusFinset M).filter
    (fun R => R ∉ murWitnessRadii M ∧ R + k ∈ murWitnessRadii (M + k))).image (· + k)

def murEntrantWitnesses (M k : ℕ) : Finset ℕ :=
  (murWitnessRadii (M + k)).filter (fun R' => R' < k)

theorem mur_wave_symmetric_linear_sum {M : ℕ} (S : Finset ℕ) (hS : ∀ r ∈ S, r ≤ M) :
    ∑ r ∈ S, ((M - r) + (M + r)) = 2 * M * S.card := by
  calc (∑ r ∈ S, ((M - r) + (M + r)))
      = ∑ _r ∈ S, 2 * M := Finset.sum_congr rfl fun r hr => by
          have := Nat.sub_add_cancel (hS r hr); linarith
    _ = 2 * M * S.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

theorem mur_secant_product_identity {M r : ℕ} (hr : r ≤ M) :
    (M - r) * (M + r) + r * r = M * M := by
  have hs := Nat.sub_add_cancel hr
  have h1 : M + r = (M - r) + 2 * r := by linarith
  calc (M - r) * (M + r) + r * r
      = (M - r) * ((M - r) + 2 * r) + r * r := by rw [h1]
    _ = ((M - r) + r) * ((M - r) + r) := by ring
    _ = M * M := by rw [hs]

theorem source_retained_wave_transport_and_upper_qr_carry
    {M r k q t W : ℕ} (hr : r ≤ M) (hq : 0 < q) :
    (M + k) - (r + k) = M - r ∧
    (M + k) + (r + k) = (M + r) + 2 * k ∧
    ((M + k) - (r + k)) * ((M + k) + (r + k)) - (M - r) * (M + r) = 2 * k * (M - r) ∧
    (q ∣ W → ((M + t * W) + (r + t * W)) % q = (M + r) % q) ∧
    ((M + r) + 2 * k) / q = (M + r) / q + ((M + r) % q + 2 * k) / q := by
  have _ := hr
  have h1 : (M + k) - (r + k) = M - r := Nat.add_sub_add_right M k r
  have h2 : (M + k) + (r + k) = (M + r) + 2 * k := by ring
  have h3 : ((M + k) - (r + k)) * ((M + k) + (r + k)) - (M - r) * (M + r) = 2 * k * (M - r) := by
    rw [h1, h2]
    have hexp : (M - r) * ((M + r) + 2 * k) = 2 * k * (M - r) + (M - r) * (M + r) := by ring
    rw [hexp, Nat.add_sub_cancel]
  have h4 : q ∣ W → ((M + t * W) + (r + t * W)) % q = (M + r) % q := by
    rintro ⟨c, rfl⟩
    have hexp : (M + t * (q * c)) + (r + t * (q * c)) = (M + r) + (2 * t * c) * q := by ring
    rw [hexp, Nat.add_mul_mod_self_right]
  have h5 : ((M + r) + 2 * k) / q = (M + r) / q + ((M + r) % q + 2 * k) / q := by
    have hdm := Nat.div_add_mod (M + r) q
    have hexp : (M + r) + 2 * k = ((M + r) % q + 2 * k) + ((M + r) / q) * q := by
      linarith [mul_comm q ((M + r) / q)]
    rw [hexp, Nat.add_mul_div_right _ _ hq, add_comm]
  exact ⟨h1, h2, h3, h4, h5⟩

theorem parabola_hypotenuse_displacement_and_rational_tangent
    {M r₁ r₂ : ℕ} (hM : 1 ≤ M) (hr12 : r₁ ≤ r₂) (hr2M : r₂ ≤ M) :
    let d := r₂ - r₁
    murSquaredHypotenuse M r₁ = 2 * (M ^ 2 + r₁ ^ 2) ∧
    (2 * M) ^ 2 = murSquaredHypotenuse M r₁ + 2 * ((M - r₁) * (M + r₁)) ∧
    (M - r₁) * (M + r₁) - (M - r₂) * (M + r₂) = d * (r₁ + r₂) ∧
    murSquaredHypotenuse M r₂ - murSquaredHypotenuse M r₁ = 2 * d * (r₁ + r₂) ∧
    murEndpointTanThetaQ M r₁ =
      (1 - murRadiusTanPhiQ M r₁) / (1 + murRadiusTanPhiQ M r₁) := by
  dsimp only
  have hr1M : r₁ ≤ M := hr12.trans hr2M
  have hs1 := Nat.sub_add_cancel hr1M
  have hs2 := Nat.sub_add_cancel hr2M
  have hsd := Nat.sub_add_cancel hr12
  -- 1. Hypotenuse = 2 * (M^2 + r₁^2):
  have hhyp1 : murSquaredHypotenuse M r₁ = 2 * (M ^ 2 + r₁ ^ 2) := by
    unfold murSquaredHypotenuse
    have he1 : M + r₁ = (M - r₁) + 2 * r₁ := by linarith
    calc (M - r₁) ^ 2 + (M + r₁) ^ 2
        = (M - r₁) ^ 2 + ((M - r₁) + 2 * r₁) ^ 2 := by rw [he1]
      _ = 2 * (((M - r₁) + r₁) ^ 2 + r₁ ^ 2) := by ring
      _ = 2 * (M ^ 2 + r₁ ^ 2) := by rw [hs1]
  have hhyp2 : murSquaredHypotenuse M r₂ = 2 * (M ^ 2 + r₂ ^ 2) := by
    unfold murSquaredHypotenuse
    have he2 : M + r₂ = (M - r₂) + 2 * r₂ := by linarith
    calc (M - r₂) ^ 2 + (M + r₂) ^ 2
        = (M - r₂) ^ 2 + ((M - r₂) + 2 * r₂) ^ 2 := by rw [he2]
      _ = 2 * (((M - r₂) + r₂) ^ 2 + r₂ ^ 2) := by ring
      _ = 2 * (M ^ 2 + r₂ ^ 2) := by rw [hs2]
  -- 2. (2M)^2 = H + 2N:
  have hpar_hyp : (2 * M) ^ 2 = murSquaredHypotenuse M r₁ + 2 * ((M - r₁) * (M + r₁)) := by
    have hsec := mur_secant_product_identity hr1M
    rw [hhyp1]
    nlinarith
  -- 3. Secant product displacement:
  have hr2_sq : r₂ ^ 2 = r₁ ^ 2 + (r₂ - r₁) * (r₁ + r₂) := by
    have hr_add : r₂ = (r₂ - r₁) + r₁ := hsd.symm
    calc r₂ ^ 2 = ((r₂ - r₁) + r₁) ^ 2 := by rw [← hr_add]
      _ = r₁ ^ 2 + (r₂ - r₁) * (r₁ + ((r₂ - r₁) + r₁)) := by ring
      _ = r₁ ^ 2 + (r₂ - r₁) * (r₁ + r₂) := by rw [hsd]
  have hdisp_prod : (M - r₁) * (M + r₁) - (M - r₂) * (M + r₂) = (r₂ - r₁) * (r₁ + r₂) := by
    have s1 := mur_secant_product_identity hr1M
    have s2 := mur_secant_product_identity hr2M
    apply Nat.sub_eq_of_eq_add
    nlinarith
  -- 4. Hypotenuse displacement:
  have hdisp_hyp : murSquaredHypotenuse M r₂ - murSquaredHypotenuse M r₁ = 2 * (r₂ - r₁) * (r₁ + r₂) := by
    rw [hhyp1, hhyp2, hr2_sq]
    apply Nat.sub_eq_of_eq_add
    ring
  -- 5. Rational tangent law:
  have htan : murEndpointTanThetaQ M r₁ =
      (1 - murRadiusTanPhiQ M r₁) / (1 + murRadiusTanPhiQ M r₁) := by
    unfold murEndpointTanThetaQ murRadiusTanPhiQ
    have hM_ne : (M : ℚ) ≠ 0 := by exact_mod_cast (by linarith : M ≠ 0)
    have hsum_ne : ((M + r₁ : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (by linarith : M + r₁ ≠ 0)
    rw [Nat.cast_sub hr1M, Nat.cast_add]
    have hden_ne : 1 + (r₁ : ℚ) / (M : ℚ) ≠ 0 := by
      intro hz
      have : (M : ℚ) + (r₁ : ℚ) = 0 := by field_simp [hM_ne] at hz; linarith
      exact hsum_ne (by exact_mod_cast this)
    field_simp [hM_ne, hsum_ne, hden_ne]
  exact ⟨hhyp1, hpar_hyp, hdisp_prod, hdisp_hyp, htan⟩

theorem master_endpoint_shear_primeSelf_expiration_and_cassini_lock
    {E a b L U k s W_z f_prev f_cur : ℤ} {M W z : ℕ}
    (hM : 3 ≤ M) (hz2 : 2 ≤ z) (hW1 : 1 ≤ W)
    (hW_div : ∀ q : ℕ, q ≤ z → Nat.Prime q → q ∣ W) :
    let f_next := f_cur + f_prev
    let s_cas := f_next * f_prev - f_cur ^ 2
    parabolaEvalZ E b - parabolaEvalZ E a = (b - a) * (E - a - b) ∧
    generalEndpointShearDelta L U k s = 2 * k * L + s * (U - L + 2 * k) - s ^ 2 ∧
    (L + U = E → generalEndpointShearDelta L U W_z W_z = W_z * E + W_z ^ 2) ∧
    (MURminWindowRules.murProperScreenedRadii (M + W) z).card +
      (MURminWindowRules.murPrimeSelfRescueRadii M z).card =
      (MURminWindowRules.murProperScreenedRadii M z).card +
        (murStep2WEntrantRadii M W z).card ∧
    f_prev ^ 2 - s_cas = f_cur * (f_cur - f_prev) ∧
    f_cur ^ 2 + s_cas = f_prev * (f_cur + f_prev) ∧
    (f_cur ^ 2 + s_cas) * (f_prev ^ 2 - s_cas) =
      f_cur * f_prev * (f_cur ^ 2 - f_prev ^ 2) := by
  dsimp only
  have h1 : parabolaEvalZ E b - parabolaEvalZ E a = (b - a) * (E - a - b) := by
    unfold parabolaEvalZ; ring
  have h2 : generalEndpointShearDelta L U k s = 2 * k * L + s * (U - L + 2 * k) - s ^ 2 := by
    unfold generalEndpointShearDelta; ring
  have h3 : L + U = E → generalEndpointShearDelta L U W_z W_z = W_z * E + W_z ^ 2 := by
    intro hLU; unfold generalEndpointShearDelta; rw [← hLU]; ring
  -- +2W prime-self expiration turnover:
  have h2_dvd_W : 2 ∣ W := hW_div 2 hz2 Nat.prime_two
  have hcarry_eq : (MURminWindowRules.murProperScreenedRadii (M + W) z).filter (fun R => R < M - 2) =
      MURminWindowRules.murRawScreenedRadii M z := by
    ext R
    simp only [MURminWindowRules.murProperScreenedRadii, MURminWindowRules.murRawScreenedRadii,
      LimitsAndBounds.LPFownershipRules.midpointOddRadiusFinset, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨⟨⟨_, hodd_MW⟩, hadm_lo, hadm_hi⟩, hR_lt⟩
      have hM2_s : M - 2 + 2 = M := Nat.sub_add_cancel (by linarith)
      have hlo3 : 3 ≤ M - R := Nat.le_sub_of_add_le (by linarith)
      have hMW_lo : M + W - R = (M - R) + W :=
        Nat.sub_eq_of_eq_add (by have := Nat.sub_add_cancel (by linarith : R ≤ M); linarith)
      have hodd_M : (M - R) % 2 = 1 := by
        rw [hMW_lo, Nat.add_mod, Nat.mod_eq_zero_of_dvd h2_dvd_W, add_zero, Nat.mod_mod] at hodd_MW
        exact hodd_MW
      refine ⟨⟨hR_lt, hodd_M⟩, by linarith, fun q hqz hqp => ?_⟩
      have hqW : q ∣ W := hW_div q hqz hqp
      have hq_le_W : q ≤ W := Nat.le_of_dvd hW1 hqW
      obtain ⟨c, hWc⟩ := hqW
      have hmod_lo : ((M + W - R) % q) = (M - R) % q := by
        rw [hMW_lo, hWc, mul_comm q c, Nat.add_mul_mod_self_right]
      have hmod_hi : ((M + W + R) % q) = (M + R) % q := by
        have hexp : M + W + R = (M + R) + c * q := by rw [hWc]; ring
        rw [hexp, Nat.add_mul_mod_self_right]
      have hgt_lo : q < M + W - R := by linarith
      have hgt_hi : q < M + W + R := by linarith
      have hlo_nz : (Topologies.ModularTopologies.qrEncode (M - R) q).2 ≠ 0 := by
        rcases hadm_lo.2 q hqz hqp with hnz | heq
        · unfold Topologies.ModularTopologies.qrEncode at hnz ⊢; dsimp only at hnz ⊢; rwa [← hmod_lo]
        · linarith
      have hhi_nz : (Topologies.ModularTopologies.qrEncode (M + R) q).2 ≠ 0 := by
        rcases hadm_hi.2 q hqz hqp with hnz | heq
        · unfold Topologies.ModularTopologies.qrEncode at hnz ⊢; dsimp only at hnz ⊢; rwa [← hmod_hi]
        · linarith
      exact ⟨hlo_nz, hhi_nz⟩
    · rintro ⟨⟨hR_lt, hodd_M⟩, _, hall_nz⟩
      have hM2_s : M - 2 + 2 = M := Nat.sub_add_cancel (by linarith)
      have hlo3 : 3 ≤ M - R := Nat.le_sub_of_add_le (by linarith)
      have hMW_lo : M + W - R = (M - R) + W :=
        Nat.sub_eq_of_eq_add (by have := Nat.sub_add_cancel (by linarith : R ≤ M); linarith)
      have hR_lt_MW : R < M + W - 2 := by
        have := Nat.sub_add_cancel (by linarith : 2 ≤ M + W); linarith
      have hodd_MW : (M + W - R) % 2 = 1 := by
        rw [hMW_lo, Nat.add_mod, Nat.mod_eq_zero_of_dvd h2_dvd_W, add_zero, Nat.mod_mod, hodd_M]
      refine ⟨⟨⟨hR_lt_MW, hodd_MW⟩, ⟨by linarith, fun q hqz hqp => Or.inl ?_⟩,
        ⟨by linarith, fun q hqz hqp => Or.inl ?_⟩⟩, hR_lt⟩
      · obtain ⟨c, hWc⟩ := hW_div q hqz hqp
        unfold Topologies.ModularTopologies.qrEncode; dsimp only
        rw [hMW_lo, hWc, mul_comm q c, Nat.add_mul_mod_self_right]
        exact (hall_nz q hqz hqp).1
      · obtain ⟨c, hWc⟩ := hW_div q hqz hqp
        unfold Topologies.ModularTopologies.qrEncode; dsimp only
        have hexp : M + W + R = (M + R) + c * q := by rw [hWc]; ring
        rw [hexp, Nat.add_mul_mod_self_right]
        exact (hall_nz q hqz hqp).2
  have hsplit_MW : (MURminWindowRules.murProperScreenedRadii (M + W) z).card =
      (MURminWindowRules.murRawScreenedRadii M z).card + (murStep2WEntrantRadii M W z).card := by
    unfold murStep2WEntrantRadii
    rw [← hcarry_eq]
    set S_MW := MURminWindowRules.murProperScreenedRadii (M + W) z
    have hdisj : Disjoint (S_MW.filter (fun R => R < M - 2)) (S_MW.filter (fun R => M - 2 ≤ R)) :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 => not_le_of_gt h1 h2
    have hunion : S_MW.filter (fun R => R < M - 2) ∪ S_MW.filter (fun R => M - 2 ≤ R) = S_MW := by
      ext R; simp only [Finset.mem_union, Finset.mem_filter]
      exact ⟨fun h => h.elim And.left And.left,
        fun hR => (lt_or_ge R (M - 2)).elim (fun h => Or.inl ⟨hR, h⟩) (fun h => Or.inr ⟨hR, h⟩)⟩
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hsplit_M := (MURminWindowRules.properScreened_raw_rescue_split_and_sqrt_horizon (z := z) hM).2.2.1
  exact ⟨h1, h2, h3, by linarith, by ring, by ring, by ring⟩

theorem esr6_signed_witness_balance_and_s14_reserve_continuation
    {M k : ℕ} {D6_curr T_curr C_curr D6_next T_next C_next : ℤ}
    (hM : 3 ≤ M)
    (hD_curr : D6_curr = ((murWitnessRadii M).card : ℤ) + T_curr)
    (hD_next : D6_next = ((murWitnessRadii (M + 1)).card : ℤ) + T_next) :
    let σ_curr := C_curr - T_curr
    let Z_curr := D6_curr - C_curr
    let σ_next := C_next - T_next
    let Z_next := D6_next - C_next
    let L_1 := ((murLostWitnesses M 1).card : ℤ)
    let G_1 := ((murGainedCarriedWitnesses M 1).card : ℤ)
    let diag_M1 : ℤ := if Nat.Prime (M + 1) then 1 else 0
    (murWitnessRadii (M + k)).card + (murLostWitnesses M k).card =
      (murWitnessRadii M).card + (murGainedCarriedWitnesses M k).card + (murEntrantWitnesses M k).card ∧
    (murEntrantWitnesses M 1).card = (if Nat.Prime (M + 1) then 1 else 0) ∧
    Z_curr + σ_curr = ((murWitnessRadii M).card : ℤ) ∧
    Z_next + σ_next = ((murWitnessRadii (M + 1)).card : ℤ) ∧
    Z_next + L_1 + σ_next = Z_curr + G_1 + diag_M1 + σ_curr ∧
    (0 ≤ σ_next → L_1 + σ_next < Z_curr + G_1 + diag_M1 + σ_curr →
      0 < Z_next ∧ 1 ≤ (murWitnessRadii (M + 1)).card) := by
  dsimp only
  -- 1. General k-step signed witness balance:
  have hk_bal_any : ∀ step : ℕ,
      (murWitnessRadii (M + step)).card + (murLostWitnesses M step).card =
        (murWitnessRadii M).card + (murGainedCarriedWitnesses M step).card + (murEntrantWitnesses M step).card := by
    intro step
    set W_M := murWitnessRadii M
    set W_next := murWitnessRadii (M + step)
    set Kept := W_M.filter (fun R => R + step ∈ W_next)
    have hM_split : W_M.card = Kept.card + (murLostWitnesses M step).card := by
      unfold murLostWitnesses
      have hd : Disjoint Kept (W_M.filter (fun R => R + step ∉ W_next)) :=
        Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
      have hu : Kept ∪ W_M.filter (fun R => R + step ∉ W_next) = W_M := by
        ext R; simp only [Kept, Finset.mem_union, Finset.mem_filter]
        exact ⟨fun h => h.elim And.left And.left,
          fun hR => (em (R + step ∈ W_next)).elim (fun hi => Or.inl ⟨hR, hi⟩) (fun hn => Or.inr ⟨hR, hn⟩)⟩
      rw [← Finset.card_union_of_disjoint hd, hu]
    set Carried := W_next.filter (fun R' => step ≤ R')
    have hnext_split : W_next.card = Carried.card + (murEntrantWitnesses M step).card := by
      unfold murEntrantWitnesses
      have hd : Disjoint Carried (W_next.filter (fun R' => R' < step)) :=
        Finset.disjoint_filter.mpr fun _ _ h1 h2 => not_lt_of_ge h1 h2
      have hu : Carried ∪ W_next.filter (fun R' => R' < step) = W_next := by
        ext R'; simp only [Carried, Finset.mem_union, Finset.mem_filter]
        exact ⟨fun h => h.elim And.left And.left,
          fun hR => (le_or_gt step R').elim (fun hi => Or.inl ⟨hR, hi⟩) (fun hl => Or.inr ⟨hR, hl⟩)⟩
      rw [← Finset.card_union_of_disjoint hd, hu]
    have hcar_disj : Disjoint (Kept.image (· + step)) (murGainedCarriedWitnesses M step) := by
      rw [Finset.disjoint_left]
      intro R' h1 h2
      obtain ⟨R₁, hR₁, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨R₂, hR₂, heq⟩ := Finset.mem_image.mp h2
      have hR_eq : R₁ = R₂ := Nat.add_right_cancel heq.symm
      subst hR_eq
      exact (Finset.mem_filter.mp hR₂).2.1 (Finset.mem_filter.mp hR₁).1
    have hcar_union : Kept.image (· + step) ∪ murGainedCarriedWitnesses M step = Carried := by
      ext R'
      simp only [Kept, Carried, murGainedCarriedWitnesses, Finset.mem_union, Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro (⟨R, ⟨_, hWn⟩, rfl⟩ | ⟨R, ⟨_, _, hWn⟩, rfl⟩)
        · exact ⟨hWn, Nat.le_add_left step R⟩
        · exact ⟨hWn, Nat.le_add_left step R⟩
      · rintro ⟨hWn, hge⟩
        set R := R' - step
        have hR_add : R + step = R' := Nat.sub_add_cancel hge
        have hRM_next := (Finset.mem_filter.mp hWn).1
        obtain ⟨hR'_rng, hodd'⟩ := Finset.mem_filter.mp hRM_next
        have hR'_lt : R' < M + step - 2 := Finset.mem_range.mp hR'_rng
        have hR_lt : R < M - 2 := by
          have hs1 := Nat.sub_add_cancel (by linarith : 2 ≤ M)
          have hs2 := Nat.sub_add_cancel (by linarith : 2 ≤ M + step)
          linarith
        have hlo_eq : (M + step) - R' = M - R := by
          rw [← hR_add]; exact Nat.add_sub_add_right M step R
        have hRM : R ∈ LimitsAndBounds.LPFownershipRules.midpointOddRadiusFinset M :=
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hR_lt, hlo_eq ▸ hodd'⟩
        by_cases hWM : R ∈ W_M
        · exact Or.inl ⟨R, ⟨hWM, hR_add.symm ▸ hWn⟩, hR_add⟩
        · exact Or.inr ⟨R, ⟨hRM, hWM, hR_add.symm ▸ hWn⟩, hR_add⟩
    have hcar_card : Carried.card = Kept.card + (murGainedCarriedWitnesses M step).card := by
      rw [← hcar_union, Finset.card_union_of_disjoint hcar_disj,
        Finset.card_image_of_injective _ (fun _ _ h => Nat.add_right_cancel h)]
    linarith
  -- 2. k = 1 diagonal entrant law:
  have hent1 : (murEntrantWitnesses M 1).card = (if Nat.Prime (M + 1) then 1 else 0) := by
    by_cases hp1 : Nat.Prime (M + 1)
    · rw [ite_eq_left hp1]
      have heq0 : murEntrantWitnesses M 1 = {0} := by
        ext R'
        simp only [murEntrantWitnesses, murWitnessRadii,
          LimitsAndBounds.LPFownershipRules.midpointOddRadiusFinset,
          Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
        constructor
        · intro h; exact Nat.lt_one_iff.mp h.2
        · rintro rfl
          have hodd1 : (M + 1) % 2 = 1 := hp1.eq_two_or_odd.resolve_left (by linarith)
          have hlt_2 : 0 < M + 1 - 2 := by
            have := Nat.sub_add_cancel (by linarith : 2 ≤ M + 1); linarith
          exact ⟨⟨⟨hlt_2, by simpa using hodd1⟩, by simpa using hp1, by simpa using hp1⟩, zero_lt_one⟩
      rw [heq0, Finset.card_singleton]
    · rw [ite_eq_right hp1]
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro R' hR'
      obtain ⟨hWn, hlt1⟩ := Finset.mem_filter.mp hR'
      obtain rfl : R' = 0 := Nat.lt_one_iff.mp hlt1
      have hp_lo := (Finset.mem_filter.mp hWn).2.1
      rw [Nat.sub_zero] at hp_lo
      exact hp1 hp_lo
  -- 3. S14 signed reserve continuation:
  have h1_step := hk_bal_any 1
  rw [hent1] at h1_step
  have h1_Z : ((murWitnessRadii (M + 1)).card : ℤ) + ((murLostWitnesses M 1).card : ℤ) =
      ((murWitnessRadii M).card : ℤ) + ((murGainedCarriedWitnesses M 1).card : ℤ) +
        (if Nat.Prime (M + 1) then (1 : ℤ) else 0) := by
    have hc : ((if Nat.Prime (M + 1) then (1 : ℕ) else 0 : ℕ) : ℤ) =
        if Nat.Prime (M + 1) then (1 : ℤ) else 0 := by split_ifs <;> rfl
    rw [← hc]
    exact_mod_cast h1_step
  refine ⟨hk_bal_any k, hent1, by linarith, by linarith, by linarith, ?_⟩
  intro hσ_nn hstrict
  have hZ_pos : 0 < D6_next - C_next := by linarith
  have hW_pos_Z : (1 : ℤ) ≤ ((murWitnessRadii (M + 1)).card : ℤ) := by linarith
  exact ⟨hZ_pos, by exact_mod_cast hW_pos_Z⟩

end

end ExactFlickerTheorem.Operations.MUR.MURWaveSymmetricSumRules
