module

public import PrimePulseGenerator.PrimeKnowledgeRules
public import Topologies.ModularTopologies
public import Mathlib.Algebra.Polynomial.Eval.Defs

set_option autoImplicit false

namespace ExactFlickerTheorem.PrimePulseGenerator.PrimeWavePulseGeneratorSource

@[expose] public section

/-- Prefix survivors `[0, W)` coprime to wheel modulus `W` (re-exporting `unitResidueFinset W`). -/
abbrev prefixSurvivors (W : ℕ) : Finset ℕ :=
  Topologies.ModularTopologies.unitResidueFinset W

/-- `q` replicated copies `{m < q * W | Coprime m W}` prior to `q`-strike deletion. -/
def replicatedPrefix (W q : ℕ) : Finset ℕ :=
  (Finset.range (q * W)).filter (fun m => Nat.Coprime m W)

/-- Newly struck composite coset positions `{q * a | a ∈ prefixSurvivors W}`. -/
def exactStrikeSet (W q : ℕ) (hq : 0 < q) : Finset ℕ :=
  (prefixSurvivors W).map ⟨fun a => q * a, fun _ _ h => Nat.eq_of_mul_eq_mul_left hq h⟩

/-- Prefix-Wave generating polynomials `P_W(x)`, `R_{W,q}(x)`, and `Z_{W,q}(x)` over `Polynomial ℤ`. -/
noncomputable def P_poly (W : ℕ) : Polynomial ℤ :=
  ∑ a ∈ prefixSurvivors W, (Polynomial.X : Polynomial ℤ) ^ a

noncomputable def R_poly (W q : ℕ) : Polynomial ℤ :=
  ∑ j ∈ Finset.range q, (Polynomial.X : Polynomial ℤ) ^ (j * W)

noncomputable def Z_poly (W q : ℕ) : Polynomial ℤ :=
  ∑ a ∈ prefixSurvivors W, (Polynomial.X : Polynomial ℤ) ^ (q * a)

/-- Set of first non-unit Prefix-Wave survivors across primorial stages (`min'(prefixSurvivors W \ {1})`). -/
def PrefixWaveSurvivorPrimeSet : Set ℕ :=
  {p : ℕ | 2 ≤ p ∧ ∀ q : ℕ, Nat.Prime q → q * q ≤ p → ¬ (q ∣ p)}

/-- **`P(n+1)` Version 4: Constructive Unique-Struck-Copy Index `j_q(W, a)` (`(a + j_q * W) % q = 0`, reducible by pure `rfl`) & Struck-Copy Quotient Permutation `b_q(a)`:** -/
def uniqueStruckCopyMod (W q a : ℕ) : ℕ :=
  ((List.range q).find? (fun j => (a + j * W) % q == 0)).getD 0

def struckCopyQuotientPerm (W q a : ℕ) : ℕ :=
  (a + uniqueStruckCopyMod W q a * W) / q

/-- **`TrackA_PrimorialOwnerPopulation_v0_7_0` Raw Primorial First-Owner `LPF(gcd(W, r))` & Owner Fiber (`Native Prime Gen` §9):** -/
def rawPrimorialOwner (W r : ℕ) : ℕ :=
  (Nat.gcd W r).minFac

def primorialRawOwnerFiber (W p : ℕ) : Finset ℕ :=
  ((Finset.range W).filter (fun r => ¬ Nat.Coprime W r)).filter
    (fun r => rawPrimorialOwner W r = p)

private theorem mem_replicatedPrefix_iff {W q m : ℕ} (hW : 0 < W) :
    m ∈ replicatedPrefix W q ↔
      ∃ a ∈ prefixSurvivors W, ∃ j ∈ Finset.range q, a + j * W = m := by
  simp only [replicatedPrefix, prefixSurvivors, Topologies.ModularTopologies.unitResidueFinset,
    Finset.mem_filter, Finset.mem_range]
  constructor
  · intro ⟨hm_lt, hm_cop⟩
    refine ⟨m % W, ⟨Nat.mod_lt m hW, ?_⟩, m / W, (Nat.div_lt_iff_lt_mul hW).mpr hm_lt, ?_⟩
    · rw [Nat.Coprime, ← Nat.gcd_rec W m, Nat.gcd_comm]
      exact hm_cop
    · rw [mul_comm, Nat.mod_add_div]
  · rintro ⟨a, ⟨ha_lt, ha_cop⟩, j, hj_lt, rfl⟩
    refine ⟨?_, ?_⟩
    · calc
        a + j * W < W + j * W := Nat.add_lt_add_right ha_lt (j * W)
        _ = (j + 1) * W := by ring
        _ ≤ q * W := Nat.mul_le_mul_right W (Nat.succ_le_of_lt hj_lt)
    · simpa [Nat.Coprime, Nat.add_mul_mod_self_right] using ha_cop

theorem filter_not_dvd_replicatedPrefix {W q : ℕ} (hq : Nat.Prime q) :
    (replicatedPrefix W q).filter (fun m => ¬ (q ∣ m)) = prefixSurvivors (q * W) := by
  ext m
  simp only [Finset.mem_filter, replicatedPrefix, prefixSurvivors,
    Topologies.ModularTopologies.unitResidueFinset, Finset.mem_range]
  constructor
  · rintro ⟨⟨hm_lt, hm_copW⟩, hnot_dvd⟩
    have hm_copq : Nat.Coprime m q := (hq.coprime_iff_not_dvd.mpr hnot_dvd).symm
    exact ⟨hm_lt, Nat.Coprime.mul_right hm_copq hm_copW⟩
  · rintro ⟨hm_lt, hm_cop_qW⟩
    have hm_copq : Nat.Coprime m q := hm_cop_qW.coprime_mul_right_right
    have hm_copW : Nat.Coprime m W := hm_cop_qW.coprime_mul_left_right
    exact ⟨⟨hm_lt, hm_copW⟩, hq.coprime_iff_not_dvd.mp hm_copq.symm⟩

theorem filter_dvd_replicatedPrefix {W q : ℕ} (hq : Nat.Prime q) (hqW : ¬ (q ∣ W)) :
    (replicatedPrefix W q).filter (fun m => q ∣ m) = exactStrikeSet W q hq.pos := by
  have hcop_qW : Nat.Coprime q W := hq.coprime_iff_not_dvd.mpr hqW
  ext m
  simp only [Finset.mem_filter, replicatedPrefix, exactStrikeSet, prefixSurvivors,
    Topologies.ModularTopologies.unitResidueFinset, Finset.mem_map, Finset.mem_range]
  constructor
  · rintro ⟨⟨hm_lt, hm_copW⟩, ⟨a, rfl⟩⟩
    refine ⟨a, ⟨lt_of_mul_lt_mul_left hm_lt (Nat.zero_le q), ?_⟩, rfl⟩
    exact hm_copW.symm.coprime_mul_left_right.symm
  · rintro ⟨a, ⟨ha_lt, ha_copW⟩, rfl⟩
    exact ⟨⟨Nat.mul_lt_mul_of_pos_left ha_lt hq.pos, Nat.Coprime.mul_left hcop_qW ha_copW⟩,
      dvd_mul_right q a⟩

private theorem P_poly_mul_R_poly (W q : ℕ) (hW : 0 < W) :
    P_poly W * R_poly W q = ∑ m ∈ replicatedPrefix W q, (Polynomial.X : Polynomial ℤ) ^ m := by
  rw [P_poly, R_poly, Finset.sum_mul]
  simp_rw [Finset.mul_sum, ← pow_add, ← Finset.sum_product']
  symm
  refine Finset.sum_bij (fun m _ => (m % W, m / W)) ?_ ?_ ?_ ?_
  · intro m hm
    rw [replicatedPrefix, Finset.mem_filter, Finset.mem_range] at hm
    rw [Finset.mem_product, prefixSurvivors, Topologies.ModularTopologies.unitResidueFinset,
      Finset.mem_filter, Finset.mem_range, Finset.mem_range]
    refine ⟨⟨Nat.mod_lt m hW, ?_⟩, (Nat.div_lt_iff_lt_mul hW).mpr hm.1⟩
    rw [Nat.Coprime, ← Nat.gcd_rec W m, Nat.gcd_comm]
    exact hm.2
  · intro m₁ _ m₂ _ h
    have h1 : m₁ % W = m₂ % W := congrArg Prod.fst h
    have h2 : m₁ / W = m₂ / W := congrArg Prod.snd h
    rw [← Nat.div_add_mod m₁ W, ← Nat.div_add_mod m₂ W, h1, h2]
  · rintro ⟨a, j⟩ haj
    rw [Finset.mem_product, prefixSurvivors, Topologies.ModularTopologies.unitResidueFinset,
      Finset.mem_filter, Finset.mem_range, Finset.mem_range] at haj
    rcases haj with ⟨⟨ha_lt, ha_cop⟩, hj_lt⟩
    refine ⟨a + j * W, ?_, ?_⟩
    · rw [mem_replicatedPrefix_iff hW]
      exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ha_lt, ha_cop⟩,
        j, Finset.mem_range.mpr hj_lt, rfl⟩
    · apply Prod.ext
      · simp [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ha_lt]
      · rw [Nat.add_mul_div_right _ _ hW, Nat.div_eq_of_lt ha_lt, zero_add]
  · intro m _
    dsimp only
    rw [mul_comm (m / W) W, Nat.mod_add_div]

private theorem poly_finset_sum_comp {α : Type*} [DecidableEq α] (S : Finset α)
    (f : α → Polynomial ℤ) (g : Polynomial ℤ) :
    (∑ a ∈ S, f a).comp g = ∑ a ∈ S, (f a).comp g := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.add_comp, ih]

private theorem poly_finset_sum_eval_one {α : Type*} [DecidableEq α] (S : Finset α) (e : α → ℕ) :
    (∑ a ∈ S, (Polynomial.X : Polynomial ℤ) ^ (e a)).eval 1 = (S.card : ℤ) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, Polynomial.eval_add,
      Polynomial.eval_pow, Polynomial.eval_X, one_pow, ih, Nat.cast_add, Nat.cast_one]
    ring

private theorem prefixSurvivors_card_eq_totient (W : ℕ) :
    (prefixSurvivors W).card = Nat.totient W := by
  unfold prefixSurvivors Topologies.ModularTopologies.unitResidueFinset Nat.totient
  congr 1
  ext r
  simp only [Finset.mem_filter, Nat.coprime_comm]

private theorem replicatedPrefix_card (W q : ℕ) (hW : 0 < W) :
    (replicatedPrefix W q).card = q * Nat.totient W := by
  have h1 := poly_finset_sum_eval_one (replicatedPrefix W q) id
  dsimp only [id] at h1
  rw [← P_poly_mul_R_poly W q hW, Polynomial.eval_mul, P_poly, R_poly,
    poly_finset_sum_eval_one, poly_finset_sum_eval_one, Finset.card_range,
    prefixSurvivors_card_eq_totient, mul_comm] at h1
  exact Nat.cast_injective h1.symm

/-- **`P(n+1)` Version 5 (`S1ML-EQ-148/149`, `OEIS F0215/F0216`):** -/
theorem prefix_wave_next_prime_recurrence {W q : ℕ}
    (hW : 0 < W) (hq : Nat.Prime q) (hqW : ¬ (q ∣ W)) :
    Z_poly W q = (P_poly W).comp ((Polynomial.X : Polynomial ℤ) ^ q) ∧
    P_poly (q * W) = P_poly W * R_poly W q - Z_poly W q ∧
    (P_poly (q * W)).eval 1 = ((q : ℤ) - 1) * (P_poly W).eval 1 ∧
    (P_poly W).eval 1 = (Nat.totient W : ℤ) := by
  have hZ_comp : Z_poly W q = (P_poly W).comp ((Polynomial.X : Polynomial ℤ) ^ q) := by
    unfold Z_poly P_poly
    rw [poly_finset_sum_comp]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Polynomial.pow_comp, Polynomial.X_comp, ← pow_mul, mul_comm]
  have h_rec : P_poly (q * W) = P_poly W * R_poly W q - Z_poly W q := by
    rw [P_poly_mul_R_poly W q hW]
    have hsplit := (Finset.sum_filter_add_sum_filter_not (replicatedPrefix W q)
      (fun m => q ∣ m) (fun m => (Polynomial.X : Polynomial ℤ) ^ m)).symm
    rw [filter_dvd_replicatedPrefix hq hqW, filter_not_dvd_replicatedPrefix hq] at hsplit
    have hZ : (∑ m ∈ exactStrikeSet W q hq.pos, (Polynomial.X : Polynomial ℤ) ^ m) = Z_poly W q := by
      rw [exactStrikeSet, Finset.sum_map]
      rfl
    rw [hZ, ← P_poly] at hsplit
    rw [hsplit]
    ring
  have hP_eval : (P_poly W).eval 1 = (Nat.totient W : ℤ) := by
    unfold P_poly
    rw [poly_finset_sum_eval_one, prefixSurvivors_card_eq_totient]
  have hR_eval : (R_poly W q).eval 1 = (q : ℤ) := by
    unfold R_poly
    rw [poly_finset_sum_eval_one, Finset.card_range]
  have hZ_eval : (Z_poly W q).eval 1 = (P_poly W).eval 1 := by
    unfold Z_poly P_poly
    rw [poly_finset_sum_eval_one, poly_finset_sum_eval_one]
  refine ⟨hZ_comp, h_rec, ?_, hP_eval⟩
  rw [h_rec, Polynomial.eval_sub, Polynomial.eval_mul, hR_eval, hZ_eval]
  ring

private theorem unique_mod_copy_spec {W q : ℕ} (hq : Nat.Prime q) (hqW : ¬ (q ∣ W)) (a : ℕ) :
    uniqueStruckCopyMod W q a < q ∧
    q ∣ (a + uniqueStruckCopyMod W q a * W) ∧
    (∀ j : ℕ, j < q → q ∣ (a + j * W) → j = uniqueStruckCopyMod W q a) := by
  have hcop : Nat.Coprime q W := hq.coprime_iff_not_dvd.mpr hqW
  have h_inj_mod : Set.InjOn (fun j => (a + j * W) % q) (↑(Finset.range q) : Set ℕ) := by
    intro j₁ hj₁ j₂ hj₂ heq
    dsimp only at heq
    rw [Finset.mem_coe, Finset.mem_range] at hj₁ hj₂
    wlog hle : j₁ ≤ j₂ generalizing j₁ j₂
    · exact (this hj₂ hj₁ heq.symm (Nat.le_of_not_ge hle)).symm
    have hdm1 : q * ((a + j₁ * W) / q) + (a + j₁ * W) % q = a + j₁ * W :=
      Nat.div_add_mod (a + j₁ * W) q
    have hdm2 : q * ((a + j₂ * W) / q) + (a + j₂ * W) % q = a + j₂ * W :=
      Nat.div_add_mod (a + j₂ * W) q
    rw [heq] at hdm1
    have hq_le : (a + j₁ * W) / q ≤ (a + j₂ * W) / q :=
      Nat.div_le_div_right (Nat.add_le_add_left (Nat.mul_le_mul_right W hle) a)
    have hdiff_W : (j₂ - j₁) * W + (a + j₁ * W) = a + j₂ * W := by
      have hsub : (j₂ - j₁) * W + j₁ * W = j₂ * W := by
        rw [← add_mul, Nat.sub_add_cancel hle]
      linarith
    have hdiff_q :
        q * (((a + j₂ * W) / q) - ((a + j₁ * W) / q)) + q * ((a + j₁ * W) / q) =
          q * ((a + j₂ * W) / q) := by
      rw [← mul_add, Nat.sub_add_cancel hq_le]
    have hdvd_prod : q ∣ (j₂ - j₁) * W :=
      ⟨((a + j₂ * W) / q) - ((a + j₁ * W) / q), by linarith⟩
    have hdvd_diff : q ∣ (j₂ - j₁) := hcop.dvd_of_dvd_mul_right hdvd_prod
    have hlt_q : j₂ - j₁ < q := lt_of_le_of_lt (Nat.sub_le j₂ j₁) hj₂
    have hdiff_zero : j₂ - j₁ = 0 := by
      by_contra hpos
      exact (Nat.not_le_of_gt hlt_q) (Nat.le_of_dvd (Nat.pos_of_ne_zero hpos) hdvd_diff)
    have := Nat.sub_add_cancel hle
    linarith
  have h_sub_range : (Finset.range q).image (fun j => (a + j * W) % q) ⊆ Finset.range q := by
    intro r hr
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hr
    exact Finset.mem_range.mpr (Nat.mod_lt _ hq.pos)
  have h_img_eq : (Finset.range q).image (fun j => (a + j * W) % q) = Finset.range q :=
    Finset.eq_of_subset_of_card_le h_sub_range
      (by rw [Finset.card_image_of_injOn h_inj_mod])
  have h0_mem : 0 ∈ (Finset.range q).image (fun j => (a + j * W) % q) := by
    rw [h_img_eq]
    exact Finset.mem_range.mpr hq.pos
  obtain ⟨j_ex, hj_ex_mem, hj_ex_mod⟩ := Finset.mem_image.mp h0_mem
  have hj_ex_lt : j_ex < q := Finset.mem_range.mp hj_ex_mem
  unfold uniqueStruckCopyMod
  cases hopt : (List.range q).find? (fun j => (a + j * W) % q == 0) with
  | none =>
    exfalso
    have hnone := List.find?_eq_none.mp hopt j_ex (List.mem_range.mpr hj_ex_lt)
    simp [hj_ex_mod] at hnone
  | some j₀ =>
    simp only [Option.getD_some]
    have hj₀_lt : j₀ < q := List.mem_range.mp (List.mem_of_find?_eq_some hopt)
    have hj₀_true := List.find?_some hopt
    have hj₀_mod : (a + j₀ * W) % q = 0 := beq_iff_eq.mp hj₀_true
    refine ⟨hj₀_lt, Nat.dvd_of_mod_eq_zero hj₀_mod, ?_⟩
    intro j hj_lt hjdvd
    exact h_inj_mod (Finset.mem_coe.mpr (Finset.mem_range.mpr hj_lt))
      (Finset.mem_coe.mpr (Finset.mem_range.mpr hj₀_lt))
      ((Nat.mod_eq_zero_of_dvd hjdvd).trans hj₀_mod.symm)

/-- **`P(n+1)` Version 4 Struck-Copy Permutation Theorem (`30 → 210`: `j_7(1) = 3, 1 + 3*30 = 91 = 7 * 13`):** -/
theorem struckCopyQuotientPerm_bijOn_and_copy_erasure {W q : ℕ}
    (hW : 2 ≤ W) (hq : Nat.Prime q) (hqW : ¬ (q ∣ W)) :
    Set.BijOn (struckCopyQuotientPerm W q)
      (↑(prefixSurvivors W) : Set ℕ) (↑(prefixSurvivors W) : Set ℕ) ∧
    P_poly (q * W) =
      ∑ a ∈ prefixSurvivors W,
        ∑ j ∈ (Finset.range q).erase (uniqueStruckCopyMod W q a),
          (Polynomial.X : Polynomial ℤ) ^ (a + j * W) ∧
    uniqueStruckCopyMod 30 7 1 = 3 ∧
    struckCopyQuotientPerm 30 7 1 = 13 := by
  have hW_pos : 0 < W := by linarith
  have hcop_qW : Nat.Coprime q W := hq.coprime_iff_not_dvd.mpr hqW
  have h_maps :
      Set.MapsTo (struckCopyQuotientPerm W q)
        (↑(prefixSurvivors W) : Set ℕ) (↑(prefixSurvivors W) : Set ℕ) := by
    intro a ha
    rw [Finset.mem_coe, prefixSurvivors, Topologies.ModularTopologies.unitResidueFinset,
      Finset.mem_filter, Finset.mem_range] at ha ⊢
    obtain ⟨ha_lt, ha_cop⟩ := ha
    obtain ⟨hj₀_lt, hj₀_dvd, _⟩ := unique_mod_copy_spec hq hqW a
    unfold struckCopyQuotientPerm
    set b := (a + uniqueStruckCopyMod W q a * W) / q
    have hqb : q * b = a + uniqueStruckCopyMod W q a * W := Nat.mul_div_cancel' hj₀_dvd
    have hqb_lt : q * b < q * W := by
      calc
        q * b = a + uniqueStruckCopyMod W q a * W := hqb
        _ < W + uniqueStruckCopyMod W q a * W := Nat.add_lt_add_right ha_lt _
        _ = (uniqueStruckCopyMod W q a + 1) * W := by ring
        _ ≤ q * W := Nat.mul_le_mul_right W (Nat.succ_le_of_lt hj₀_lt)
    have hb_lt : b < W := lt_of_mul_lt_mul_left hqb_lt (Nat.zero_le q)
    have hqb_cop : Nat.Coprime (q * b) W := by
      rw [hqb]
      simpa [Nat.Coprime, Nat.add_mul_mod_self_right] using ha_cop
    exact ⟨hb_lt, (Nat.Coprime.coprime_mul_left_right (Nat.Coprime.symm hqb_cop)).symm⟩
  have h_inj :
      Set.InjOn (struckCopyQuotientPerm W q) (↑(prefixSurvivors W) : Set ℕ) := by
    intro a₁ ha₁ a₂ ha₂ heq
    rw [Finset.mem_coe, prefixSurvivors, Topologies.ModularTopologies.unitResidueFinset,
      Finset.mem_filter, Finset.mem_range] at ha₁ ha₂
    obtain ⟨_, hdvd₁, _⟩ := unique_mod_copy_spec hq hqW a₁
    obtain ⟨_, hdvd₂, _⟩ := unique_mod_copy_spec hq hqW a₂
    have hmul₁ : q * struckCopyQuotientPerm W q a₁ = a₁ + uniqueStruckCopyMod W q a₁ * W :=
      Nat.mul_div_cancel' hdvd₁
    have hmul₂ : q * struckCopyQuotientPerm W q a₂ = a₂ + uniqueStruckCopyMod W q a₂ * W :=
      Nat.mul_div_cancel' hdvd₂
    have hsum_eq : a₁ + uniqueStruckCopyMod W q a₁ * W = a₂ + uniqueStruckCopyMod W q a₂ * W := by
      rw [← hmul₁, heq, hmul₂]
    have hmod_eq := congrArg (fun z => z % W) hsum_eq
    simpa [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ha₁.1, Nat.mod_eq_of_lt ha₂.1] using hmod_eq
  have h_surj :
      Set.SurjOn (struckCopyQuotientPerm W q)
        (↑(prefixSurvivors W) : Set ℕ) (↑(prefixSurvivors W) : Set ℕ) := by
    intro b hb
    rw [Finset.mem_coe, prefixSurvivors, Topologies.ModularTopologies.unitResidueFinset,
      Finset.mem_filter, Finset.mem_range] at hb
    obtain ⟨hb_lt, hb_cop⟩ := hb
    let a := (q * b) % W
    let j := (q * b) / W
    have ha_lt : a < W := Nat.mod_lt (q * b) hW_pos
    have hj_lt : j < q :=
      (Nat.div_lt_iff_lt_mul hW_pos).mpr (Nat.mul_lt_mul_of_pos_left hb_lt hq.pos)
    have hdm : a + j * W = q * b := by
      dsimp only [a, j]
      rw [mul_comm ((q * b) / W) W, Nat.mod_add_div]
    have ha_cop : Nat.Coprime a W := by
      have hqb_cop : Nat.Coprime (q * b) W := Nat.Coprime.mul_left hcop_qW hb_cop
      rw [Nat.Coprime, ← Nat.gcd_rec W (q * b), Nat.gcd_comm]
      exact hqb_cop
    have ha_mem : a ∈ (↑(prefixSurvivors W) : Set ℕ) := by
      rw [Finset.mem_coe, prefixSurvivors, Topologies.ModularTopologies.unitResidueFinset,
        Finset.mem_filter, Finset.mem_range]
      exact ⟨ha_lt, ha_cop⟩
    obtain ⟨_, _, hj_uniq⟩ := unique_mod_copy_spec hq hqW a
    have hj_eq : j = uniqueStruckCopyMod W q a :=
      hj_uniq j hj_lt (hdm ▸ dvd_mul_right q b)
    refine ⟨a, ha_mem, ?_⟩
    unfold struckCopyQuotientPerm
    rw [← hj_eq, hdm, Nat.mul_div_right b hq.pos]
  have h_bij :
      Set.BijOn (struckCopyQuotientPerm W q)
        (↑(prefixSurvivors W) : Set ℕ) (↑(prefixSurvivors W) : Set ℕ) :=
    ⟨h_maps, h_inj, h_surj⟩
  refine ⟨h_bij, ?_, rfl, rfl⟩
  have h_rec := (prefix_wave_next_prime_recurrence hW_pos hq hqW).2.1
  have h_prod_expand :
      P_poly W * R_poly W q =
        ∑ a ∈ prefixSurvivors W,
          ∑ j ∈ Finset.range q, (Polynomial.X : Polynomial ℤ) ^ (a + j * W) := by
    unfold P_poly R_poly
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← pow_add]
  have h_struck_sum :
      (∑ a ∈ prefixSurvivors W,
        (Polynomial.X : Polynomial ℤ) ^ (a + uniqueStruckCopyMod W q a * W)) = Z_poly W q := by
    unfold Z_poly
    refine Finset.sum_bij (fun a _ => struckCopyQuotientPerm W q a) ?_ ?_ ?_ ?_
    · intro a ha
      exact Finset.mem_coe.mp (h_maps (Finset.mem_coe.mpr ha))
    · intro a₁ ha₁ a₂ ha₂ heq
      exact h_inj (Finset.mem_coe.mpr ha₁) (Finset.mem_coe.mpr ha₂) heq
    · intro b hb
      obtain ⟨a, ha, hab⟩ := h_surj (Finset.mem_coe.mpr hb)
      exact ⟨a, Finset.mem_coe.mp ha, hab⟩
    · intro a _
      obtain ⟨_, hdvd, _⟩ := unique_mod_copy_spec hq hqW a
      unfold struckCopyQuotientPerm
      rw [Nat.mul_div_cancel' hdvd]
  have h_split_each :
      (∑ a ∈ prefixSurvivors W,
        ∑ j ∈ (Finset.range q).erase (uniqueStruckCopyMod W q a),
          (Polynomial.X : Polynomial ℤ) ^ (a + j * W)) + Z_poly W q =
      P_poly W * R_poly W q := by
    rw [← h_struck_sum, ← Finset.sum_add_distrib, h_prod_expand]
    refine Finset.sum_congr rfl fun a _ => ?_
    obtain ⟨hj₀_lt, _, _⟩ := unique_mod_copy_spec hq hqW a
    exact Finset.sum_erase_add (Finset.range q)
      (fun j => (Polynomial.X : Polynomial ℤ) ^ (a + j * W))
      (Finset.mem_range.mpr hj₀_lt)
  rw [h_rec, ← h_split_each]
  ring

theorem min_nonUnit_prefixSurvivor_eq_nextPrime
    {W p_next : ℕ} (_hW : 2 ≤ W) (hp_next : Nat.Prime p_next)
    (h_dvd_lt : ∀ q : ℕ, Nat.Prime q → q < p_next → q ∣ W)
    (h_not_dvd : ¬ (p_next ∣ W)) (h_lt_W : p_next < W) :
    p_next ∈ prefixSurvivors W ∧ ∀ m ∈ prefixSurvivors W, 2 ≤ m → p_next ≤ m := by
  have hp_mem : p_next ∈ prefixSurvivors W := by
    unfold prefixSurvivors Topologies.ModularTopologies.unitResidueFinset
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h_lt_W, hp_next.coprime_iff_not_dvd.mpr h_not_dvd⟩
  refine ⟨hp_mem, ?_⟩
  intro m hm hm2
  by_contra hlt
  have hm_lt : m < p_next := Nat.lt_of_not_ge hlt
  have hmin_prime : Nat.Prime m.minFac := Nat.minFac_prime (by linarith)
  have hmin_lt : m.minFac < p_next := lt_of_le_of_lt (Nat.minFac_le (by linarith)) hm_lt
  have hmin_dvd_W : m.minFac ∣ W := h_dvd_lt m.minFac hmin_prime hmin_lt
  have hmin_dvd_m : m.minFac ∣ m := Nat.minFac_dvd m
  have hm_cop : Nat.Coprime m W := (Finset.mem_filter.mp hm).2
  exact hmin_prime.not_dvd_one (hm_cop ▸ Nat.dvd_gcd hmin_dvd_m hmin_dvd_W)

private theorem prime_mem_of_dvd_prod {s : Finset ℕ} {r : ℕ}
    (hr_prime : Nat.Prime r) (hs_prime : ∀ q ∈ s, Nat.Prime q)
    (hdvd : r ∣ ∏ q ∈ s, q) : r ∈ s := by
  induction s using Finset.induction_on with
  | empty => exact absurd hdvd hr_prime.not_dvd_one
  | @insert b t hb iht =>
    rw [Finset.prod_insert hb, hr_prime.dvd_mul] at hdvd
    rcases hdvd with hrb | hrt
    · have hb_prime := hs_prime b (Finset.mem_insert_self b t)
      rw [(Nat.prime_dvd_prime_iff_eq hr_prime hb_prime).mp hrb]
      exact Finset.mem_insert_self b t
    · exact Finset.mem_insert_of_mem
        (iht (fun q hq => hs_prime q (Finset.mem_insert_of_mem hq)) hrt)

private theorem distinct_primes_prod_dvd_and_totient {S : Finset ℕ} {U : ℕ}
    (hS : ∀ q ∈ S, Nat.Prime q ∧ q ∣ U) :
    (∏ q ∈ S, q) ∣ U ∧
    (Nat.totient (∏ q ∈ S, q) : ℚ) =
      ((∏ q ∈ S, q : ℕ) : ℚ) * ∏ q ∈ S, (1 - 1 / (q : ℚ)) ∧
    (∀ k : ℕ, Nat.Coprime k (∏ q ∈ S, q) ↔ ∀ q ∈ S, ¬ (q ∣ k)) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert r s hr ih =>
    obtain ⟨hr_prime, hr_dvd⟩ := hS r (Finset.mem_insert_self r s)
    have hs_all : ∀ q ∈ s, Nat.Prime q ∧ q ∣ U :=
      fun q hq => hS q (Finset.mem_insert_of_mem hq)
    obtain ⟨hs_dvd, hs_tot, hs_cop_iff⟩ := ih hs_all
    have hcop_rs : Nat.Coprime r (∏ q ∈ s, q) := by
      apply hr_prime.coprime_iff_not_dvd.mpr
      intro hdvd_prod
      exact hr (prime_mem_of_dvd_prod hr_prime (fun q hq => (hs_all q hq).1) hdvd_prod)
    refine ⟨?_, ?_, ?_⟩
    · rw [Finset.prod_insert hr]
      exact hcop_rs.mul_dvd_of_dvd_of_dvd hr_dvd hs_dvd
    · rw [Finset.prod_insert hr, Finset.prod_insert hr, Nat.totient_mul hcop_rs,
        Nat.totient_prime hr_prime, Nat.cast_mul, hs_tot, Nat.cast_mul]
      have hr1 : 1 ≤ r := hr_prime.pos
      have hr_ne0 : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hr_prime.ne_zero
      rw [Nat.cast_sub hr1, Nat.cast_one]
      have hsub_mul : ((r : ℚ) - 1) = (r : ℚ) * (1 - 1 / (r : ℚ)) := by
        rw [mul_sub, mul_one, mul_one_div_cancel hr_ne0]
      rw [hsub_mul]
      ring
    · intro k
      rw [Finset.prod_insert hr, Finset.forall_mem_insert, Nat.coprime_mul_iff_right,
        hs_cop_iff k, Nat.coprime_comm, hr_prime.coprime_iff_not_dvd]

/-- **`owner_population_conservation` & Primorial Block Transport (`Native Prime Gen` §9):** -/
theorem primorial_rawOwner_population_conservation_and_block_transport
    {W p j r : ℕ} (hW1 : 1 ≤ W) :
    let P_W := (Finset.Icc 2 W).filter (fun q => Nat.Prime q ∧ q ∣ W)
    Nat.totient W + (∑ q ∈ P_W, (primorialRawOwnerFiber W q).card) = W ∧
    (Squarefree W → Nat.Prime p → p ∣ W →
      ((primorialRawOwnerFiber W p).card : ℚ) =
        ((W : ℚ) / (p : ℚ)) *
          ∏ q ∈ ((Finset.Icc 2 (p - 1)).filter (fun q => Nat.Prime q ∧ q ∣ W)),
            (1 - 1 / (q : ℚ))) ∧
    Nat.gcd W (j * W + r) = Nat.gcd W r ∧
    rawPrimorialOwner W (j * W + r) = rawPrimorialOwner W r := by
  dsimp only
  set P_W := (Finset.Icc 2 W).filter (fun q => Nat.Prime q ∧ q ∣ W)
  set N_W := (Finset.range W).filter (fun x => ¬ Nat.Coprime W x)
  have h_tot_split : Nat.totient W + N_W.card = W := by
    unfold Nat.totient N_W
    have hsum := Finset.sum_filter_add_sum_filter_not (Finset.range W)
      (fun x => W.Coprime x) (fun _ => (1 : ℕ))
    simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_range] at hsum
    exact hsum
  have h_pw_biu : P_W.biUnion (primorialRawOwnerFiber W) = N_W := by
    ext x
    simp only [Finset.mem_biUnion]
    constructor
    · rintro ⟨q, _, hx_mem⟩
      exact (Finset.mem_filter.mp hx_mem).1
    · intro hx_mem
      have h_ncop : ¬ Nat.Coprime W x := (Finset.mem_filter.mp hx_mem).2
      set q := rawPrimorialOwner W x
      have hq_prime : Nat.Prime q := Nat.minFac_prime h_ncop
      have hq_dvd_W : q ∣ W := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_left W x)
      have hq_le_W : q ≤ W := Nat.le_of_dvd hW1 hq_dvd_W
      have hq_mem : q ∈ P_W :=
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hq_prime.two_le, hq_le_W⟩, hq_prime, hq_dvd_W⟩
      exact ⟨q, hq_mem, Finset.mem_filter.mpr ⟨hx_mem, rfl⟩⟩
  have h_pdisj : Set.PairwiseDisjoint (↑P_W : Set ℕ) (primorialRawOwnerFiber W) := by
    intro q₁ _ q₂ _ hne
    change Disjoint (primorialRawOwnerFiber W q₁) (primorialRawOwnerFiber W q₂)
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    have h1 := (Finset.mem_filter.mp hx₁).2
    have h2 := (Finset.mem_filter.mp hx₂).2
    exact hne (h1.symm.trans h2)
  have h_cons : Nat.totient W + (∑ q ∈ P_W, (primorialRawOwnerFiber W q).card) = W := by
    rw [← Finset.card_biUnion h_pdisj, h_pw_biu, h_tot_split]
  have h_gcd_shift : Nat.gcd W (j * W + r) = Nat.gcd W r := by
    rw [Nat.gcd_rec W (j * W + r), Nat.gcd_rec W r]
    have hmod : (j * W + r) % W = r % W := by
      rw [add_comm (j * W) r, Nat.add_mul_mod_self_right]
    rw [hmod]
  have h_owner_shift : rawPrimorialOwner W (j * W + r) = rawPrimorialOwner W r := by
    unfold rawPrimorialOwner
    rw [h_gcd_shift]
  refine ⟨h_cons, ?_, h_gcd_shift, h_owner_shift⟩
  intro _hsqf hp hpW
  set U := W / p
  have hpU : p * U = W := Nat.mul_div_cancel' hpW
  set P_lt := (Finset.Icc 2 (p - 1)).filter (fun q => Nat.Prime q ∧ q ∣ W)
  have hPlt_U : ∀ q ∈ P_lt, Nat.Prime q ∧ q ∣ U := by
    intro q hq
    obtain ⟨hq_icc, hqp, hqW⟩ := Finset.mem_filter.mp hq
    have _hq_le : q ≤ p - 1 := (Finset.mem_Icc.mp hq_icc).2
    have hq_lt_p : q < p := by
      have := Nat.sub_add_cancel hp.pos
      linarith
    rw [← hpU] at hqW
    rcases hqp.dvd_mul.mp hqW with hqp_dvd | hqU
    · exfalso
      have heq := (Nat.prime_dvd_prime_iff_eq hqp hp).mp hqp_dvd
      linarith
    · exact ⟨hqp, hqU⟩
  obtain ⟨hQ_dvd_U, hQ_tot, hQ_cop_iff⟩ := distinct_primes_prod_dvd_and_totient hPlt_U
  set Q := ∏ q ∈ P_lt, q
  have hQ_pos : 1 ≤ Q := by
    apply Nat.pos_of_ne_zero
    rw [Finset.prod_ne_zero_iff]
    exact fun q hq => (hPlt_U q hq).1.ne_zero
  obtain ⟨K, hUK⟩ := hQ_dvd_U
  have hKQ : K * Q = U := by linarith
  have h_fiber_bij :
      primorialRawOwnerFiber W p =
        (replicatedPrefix Q K).map ⟨fun k => p * k, fun _ _ h => Nat.eq_of_mul_eq_mul_left hp.pos h⟩ := by
    ext x
    simp only [primorialRawOwnerFiber, replicatedPrefix, Finset.mem_filter, Finset.mem_range,
      Finset.mem_map]
    constructor
    · rintro ⟨⟨hx_lt, _⟩, h_own⟩
      unfold rawPrimorialOwner at h_own
      have hp_dvd_g : p ∣ Nat.gcd W x := h_own ▸ Nat.minFac_dvd (Nat.gcd W x)
      have hp_dvd_x : p ∣ x := dvd_trans hp_dvd_g (Nat.gcd_dvd_right W x)
      obtain ⟨k, rfl⟩ := hp_dvd_x
      have hk_lt : k < K * Q := by
        rw [hKQ]
        exact lt_of_mul_lt_mul_left (hpU.symm ▸ hx_lt) (Nat.zero_le p)
      refine ⟨k, ⟨hk_lt, ?_⟩, rfl⟩
      rw [hQ_cop_iff k]
      intro q hq hqk
      obtain ⟨hq_icc, hqp, hqW⟩ := Finset.mem_filter.mp hq
      have hq_lt_p : q < p := by
        have := Nat.sub_add_cancel hp.pos
        linarith [((Finset.mem_Icc.mp hq_icc).2)]
      have hq_dvd_g : q ∣ Nat.gcd W (p * k) := Nat.dvd_gcd hqW (dvd_mul_of_dvd_right hqk p)
      have hmin_le : (Nat.gcd W (p * k)).minFac ≤ q := Nat.minFac_le_of_dvd hqp.two_le hq_dvd_g
      linarith
    · rintro ⟨k, ⟨hk_lt, hk_cop⟩, rfl⟩
      have hpk_lt : p * k < W := by
        rw [← hpU, ← hKQ]
        exact Nat.mul_lt_mul_of_pos_left hk_lt hp.pos
      have hp_dvd_g : p ∣ Nat.gcd W (p * k) := Nat.dvd_gcd hpW (dvd_mul_right p k)
      have h_ncop : ¬ Nat.Coprime W (p * k) := fun h1 => hp.not_dvd_one (h1 ▸ hp_dvd_g)
      refine ⟨⟨hpk_lt, h_ncop⟩, ?_⟩
      unfold rawPrimorialOwner
      set m := (Nat.gcd W (p * k)).minFac
      have hm_prime : Nat.Prime m := Nat.minFac_prime h_ncop
      have hm_le_p : m ≤ p := Nat.minFac_le_of_dvd hp.two_le hp_dvd_g
      by_contra hne
      have hm_lt_p : m < p := lt_of_le_of_ne hm_le_p hne
      have hm_dvd_g : m ∣ Nat.gcd W (p * k) := Nat.minFac_dvd _
      have hm_dvd_W : m ∣ W := dvd_trans hm_dvd_g (Nat.gcd_dvd_left _ _)
      have hm_dvd_pk : m ∣ p * k := dvd_trans hm_dvd_g (Nat.gcd_dvd_right _ _)
      have hm_le_pred : m ≤ p - 1 := by
        have := Nat.sub_add_cancel hp.pos
        linarith
      have hm_mem : m ∈ P_lt :=
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm_prime.two_le, hm_le_pred⟩, hm_prime, hm_dvd_W⟩
      rcases hm_prime.dvd_mul.mp hm_dvd_pk with hmp | hmk
      · exact hne ((Nat.prime_dvd_prime_iff_eq hm_prime hp).mp hmp)
      · exact ((hQ_cop_iff k).mp hk_cop) m hm_mem hmk
  rw [h_fiber_bij, Finset.card_map, replicatedPrefix_card Q K hQ_pos,
    Nat.cast_mul, hQ_tot]
  have hp_ne0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hW_rat : (W : ℚ) = (p : ℚ) * ((K : ℚ) * (Q : ℚ)) := by
    have : W = p * (K * Q) := by rw [hKQ, hpU]
    rw [this, Nat.cast_mul, Nat.cast_mul]
  rw [hW_rat, mul_div_cancel_left₀ _ hp_ne0]
  ring

end

end ExactFlickerTheorem.PrimePulseGenerator.PrimeWavePulseGeneratorSource
