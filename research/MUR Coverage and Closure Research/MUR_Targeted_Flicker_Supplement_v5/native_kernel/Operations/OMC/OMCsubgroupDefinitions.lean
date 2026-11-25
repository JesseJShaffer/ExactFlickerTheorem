module

public import Operations.OMC.OMC5iBER_Definition
public import FlickerWaveform.PrefixCoset_Definition

set_option autoImplicit false

namespace ExactFlickerTheorem.Operations.OMC.OMCsubgroupDefinitions

@[expose] public section

open ExactFlickerTheorem.Topologies.ModularTopologies
  (QRCoordinate qrEncode qrDecode qrRebase modularReflect unitResidueFinset)
open ExactFlickerTheorem.Topologies.Domains.ExactExponentDomains_PrimeEx
  (eDepthExec eDepthExec_spec)

attribute [local instance 10] Classical.propDecidable

/-- Admissible `W_s`-bilateral radius coset `{r < W_s | Coprime (M + W_s - r % W_s) W_s ∧ Coprime (M + r) W_s}`. -/
def omcBilateralRadiusCoset (W_s M : ℕ) : Finset ℕ :=
  (Finset.range W_s).filter (fun r =>
    Nat.Coprime (Topologies.ModularTopologies.modularReflect W_s M r) W_s ∧
    Nat.Coprime (M + r) W_s)

/-- **General Composite/Prime & Prime-Power Paired-Ray Class Counts (`Composite-Modulus CRT` §5, `OMC` §6.8):** -/
def pairedRayClassCount (m E : ℕ) : ℕ := if m ∣ E then 1 else 2
def primePowerPairedRayCount (q j E : ℕ) : ℕ :=
  if j ≤ Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec E q then 1 else 2

/-- **Two Distinct Prime-Power Prefix-Wheel Screens (`Composite-Modulus CRT` §§6.1–6.2):** -/
def primePowerZeroAvoidCoset (p e E : ℕ) : Finset ℕ :=
  (Finset.range (p ^ e)).filter (fun r => r % (p ^ e) ≠ 0 ∧ r % (p ^ e) ≠ E % (p ^ e))
def primeSupportLiftedCoset (p e E : ℕ) : Finset ℕ :=
  (Finset.range (p ^ e)).filter (fun r => r % p ≠ 0 ∧ r % p ≠ E % p)

/-- **Generalized Composite-Modulus Compatibility & Full Wave-`QRCoordinate` State (`Composite-Modulus CRT` §§3–4, `GUARD-44`):** -/
def AreModuliCompatible (m a n b : ℕ) : Prop := a % Nat.gcd m n = b % Nat.gcd m n

structure CompositeWaveQRState (m n : ℕ) where
  q_wave : ℕ
  r_slot : ℕ
  h_lt_lcm : r_slot < Nat.lcm m n
  deriving DecidableEq, Repr

def CompositeWaveQRState.cardinal {m n : ℕ} (st : CompositeWaveQRState m n) : ℕ :=
  Topologies.ModularTopologies.qrDecode (Nat.lcm m n) (st.q_wave, st.r_slot)
def CompositeWaveQRState.rebaseLeft {m n : ℕ} (st : CompositeWaveQRState m n) :
    Topologies.ModularTopologies.QRCoordinate :=
  Topologies.ModularTopologies.qrRebase (Nat.lcm m n) m (st.q_wave, st.r_slot)

def CompositeWaveQRState.rebaseRight {m n : ℕ} (st : CompositeWaveQRState m n) :
    Topologies.ModularTopologies.QRCoordinate :=
  Topologies.ModularTopologies.qrRebase (Nat.lcm m n) n (st.q_wave, st.r_slot)

/-- **First-Owner Primorial Prefix Coset `{r < P_p | p ∣ r ∧ ∀ q < p prime, ¬ q ∣ r}` (`Composite-Modulus CRT` §16.1):** -/
noncomputable def firstOwnerPrimorialCoset (p : ℕ) : Finset ℕ :=
  let P_p := PrimePulseGenerator.FactorialPrimorialGeneratorSource.primorialUpTo p
  (Finset.range P_p).filter (fun r => p ∣ r ∧ ∀ q : ℕ, Nat.Prime q → q < p → ¬ (q ∣ r))

private theorem coprime_mod_iff {x W : ℕ} (hW : 1 ≤ W) :
    Nat.Coprime (x % W) W ↔ Nat.Coprime x W := by
  have _ := hW
  rw [Nat.Coprime, Nat.Coprime, ← Nat.gcd_rec W x, Nat.gcd_comm W x]

private theorem dvd_sub_of_mod_eq {x y d : ℕ} (hxy : x ≤ y) (hmod : x % d = y % d) :
    d ∣ y - x := by
  refine ⟨y / d - x / d, ?_⟩
  have h1 := Nat.div_add_mod x d
  have h2 := Nat.div_add_mod y d
  have hq : x / d ≤ y / d := Nat.div_le_div_right hxy
  rw [Nat.mul_sub_left_distrib]
  apply Nat.sub_eq_of_eq_add
  have h3 := Nat.sub_add_cancel (Nat.mul_le_mul_left d hq)
  rw [hmod] at h1
  linarith

theorem omcBilateralRadiusCoset_mul_odd_prime {W_s M q : ℕ}
    (hW : 2 ≤ W_s) (hq : Nat.Prime q) (hq3 : 3 ≤ q) (hqW : ¬ (q ∣ W_s)) :
    (omcBilateralRadiusCoset (q * W_s) M).card =
      (if q ∣ M then q - 1 else q - 2) * (omcBilateralRadiusCoset W_s M).card := by
  have hW1 : 1 ≤ W_s := by linarith
  have hq1 : 1 ≤ q := by linarith
  have hqW1 : 1 ≤ q * W_s := Nat.mul_pos hq.pos hW1
  have hcop_qW : Nat.Coprime q W_s := hq.coprime_iff_not_dvd.mpr hqW
  set Bq := omcBilateralRadiusCoset q M
  have hBq_card : Bq.card = if q ∣ M then q - 1 else q - 2 := by
    have hBq_eq : Bq = (Finset.range q) \ {M % q, (q - M % q) % q} := by
      ext u
      simp only [Bq, omcBilateralRadiusCoset, Finset.mem_filter, Finset.mem_sdiff,
        Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hu_lt, hrefl_cop, hadd_cop⟩
        refine ⟨hu_lt, ?_⟩
        rintro (rfl | hu_neg)
        ·-- u = M % q => modularReflect q M u = (M % q + q - M % q) % q = 0!
          have hrefl0 : modularReflect q M (M % q) = 0 := by
            unfold modularReflect
            rw [Nat.mod_eq_of_lt hu_lt, Nat.add_sub_cancel_left, Nat.mod_self]
          rw [hrefl0, Nat.coprime_zero_left] at hrefl_cop
          linarith
        · -- u = (q - M % q) % q => q ∣ M + u!
          have hdvd_Mu : q ∣ M + u := by
            rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, hu_neg]
            rcases eq_or_lt_of_le (Nat.zero_le (M % q)) with hz | hpos
            · rw [← hz]; simp
            · have hlt_sub : q - M % q < q := Nat.sub_lt hq.pos hpos
              rw [Nat.mod_eq_of_lt hlt_sub, Nat.mod_eq_of_lt hlt_sub,
                Nat.add_sub_of_le (Nat.mod_lt M hq.pos).le, Nat.mod_self]
          exact absurd hdvd_Mu (hq.coprime_iff_not_dvd.mp hadd_cop.symm)
      · rintro ⟨hu_lt, hnot⟩
        push Not at hnot
        obtain ⟨hne1, hne2⟩ := hnot
        refine ⟨hu_lt, ?_, ?_⟩
        · rw [Nat.coprime_comm, hq.coprime_iff_not_dvd]
          intro hdvd
          have hz := Nat.mod_eq_zero_of_dvd hdvd
          unfold modularReflect at hz
          rw [Nat.mod_mod, Nat.mod_eq_of_lt hu_lt] at hz
          rcases le_or_gt u (M % q) with hle | hgt
          · have hrew : M % q + q - u = (M % q - u) + 1 * q :=
              Nat.sub_eq_of_eq_add (by have := Nat.sub_add_cancel hle; linarith)
            have hlt_d : M % q - u < q := lt_of_le_of_lt (Nat.sub_le _ _) (Nat.mod_lt M hq.pos)
            rw [hrew, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt_d] at hz
            exact hne1 (le_antisymm hle (Nat.le_of_sub_eq_zero hz))
          · have hm_nn : 0 ≤ M % q := Nat.zero_le (M % q)
            have hlt_d : M % q + q - u < q :=
              Nat.sub_lt_left_of_lt_add (by linarith) (by linarith)
            have hpos_d : 0 < M % q + q - u := Nat.sub_pos_of_lt (by linarith)
            rw [Nat.mod_eq_of_lt hlt_d] at hz
            linarith
        · rw [Nat.coprime_comm, hq.coprime_iff_not_dvd]
          intro hdvd
          have hz := Nat.mod_eq_zero_of_dvd hdvd
          rw [Nat.add_mod, Nat.mod_eq_of_lt hu_lt] at hz
          rcases eq_or_lt_of_le (Nat.zero_le (M % q)) with hm0 | hm_pos
          · rw [← hm0, zero_add, Nat.mod_eq_of_lt hu_lt] at hz
            rw [← hm0] at hne1; exact hne1 hz
          · have hsum_ge : q ≤ M % q + u := by
              by_contra hlt_q
              rw [Nat.mod_eq_of_lt (Nat.lt_of_not_ge hlt_q)] at hz; linarith
            have hsum_lt : M % q + u < 2 * q := by have := Nat.mod_lt M hq.pos; linarith
            obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero hz
            have hsum_eq : M % q + u = q := by
              rcases k with _ | _ | k2 <;> nlinarith
            have hu_eq : u = (q - M % q) % q := by
              rw [Nat.mod_eq_of_lt (Nat.sub_lt hq.pos hm_pos)]
              exact Nat.eq_sub_of_add_eq' hsum_eq
            exact hne2 hu_eq
    rw [hBq_eq]
    by_cases hqM : q ∣ M
    · rw [ite_eq_left hqM]
      have hm0 : M % q = 0 := Nat.mod_eq_zero_of_dvd hqM
      have hset : ({M % q, (q - M % q) % q} : Finset ℕ) = {0} := by
        rw [hm0, Nat.sub_zero, Nat.mod_self]; simp
      have hsub : ({0} : Finset ℕ) ⊆ Finset.range q := by
        intro x hx; rw [Finset.mem_singleton.mp hx]; exact Finset.mem_range.mpr hq.pos
      rw [hset, Finset.card_sdiff_of_subset hsub, Finset.card_range, Finset.card_singleton]
    · rw [ite_eq_right hqM]
      have hm_ne0 : M % q ≠ 0 := mt Nat.dvd_of_mod_eq_zero hqM
      have hm_pos : 0 < M % q := Nat.pos_of_ne_zero hm_ne0
      have hm_lt : M % q < q := Nat.mod_lt M hq.pos
      have hsub_lt : q - M % q < q := Nat.sub_lt hq.pos hm_pos
      have hneg_eq : (q - M % q) % q = q - M % q := Nat.mod_eq_of_lt hsub_lt
      have hne_pair : M % q ≠ (q - M % q) % q := by
        rw [hneg_eq]; intro heq
        have hsum : 2 * (M % q) = q := by have := Nat.sub_add_cancel hm_lt.le; linarith
        have hq_odd : q % 2 = 1 := hq.eq_two_or_odd.resolve_left (by linarith)
        rw [← hsum, Nat.mul_mod_right] at hq_odd; norm_num at hq_odd
      have hsub : ({M % q, (q - M % q) % q} : Finset ℕ) ⊆ Finset.range q := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx2
        · exact Finset.mem_range.mpr hm_lt
        · rw [Finset.mem_singleton.mp hx2, hneg_eq]; exact Finset.mem_range.mpr hsub_lt
      rw [Finset.card_sdiff_of_subset hsub, Finset.card_range, Finset.card_pair hne_pair]
  -- Now fiber omcBilateralRadiusCoset (q * W_s) M over r % W_s ∈ omcBilateralRadiusCoset W_s M:
  rw [← hBq_card]
  have hrefl_mod_d : ∀ {d : ℕ}, 1 ≤ d → d ∣ q * W_s → ∀ r < q * W_s,
      modularReflect (q * W_s) M r % d = modularReflect d M r := by
    intro d hd1 hdvd r hr_lt
    obtain ⟨hadd1, _⟩ := Topologies.ModularTopologies.modularReflect_add_mod_and_involutive hqW1 hr_lt
    obtain ⟨hadd2, _⟩ := Topologies.ModularTopologies.modularReflect_add_mod_and_involutive hd1 (Nat.mod_lt r hd1)
    have hmod_d := congrArg (· % d) hadd1
    rw [Nat.mod_mod_of_dvd _ hdvd, Nat.mod_mod_of_dvd _ hdvd, Nat.add_mod] at hmod_d
    have hrefl2 : modularReflect d M (r % d) = modularReflect d M r := by
      unfold modularReflect; rw [Nat.mod_mod]
    rw [hrefl2] at hadd2
    -- Both u₁ := modularReflect (q*W_s) M r % d and u₂ := modularReflect d M r are < d with (r % d + u) % d = M % d:
    set u₁ := modularReflect (q * W_s) M r % d
    set u₂ := modularReflect d M r
    have hu1_lt : u₁ < d := Nat.mod_lt _ hd1
    have hu2_lt : u₂ < d := Nat.mod_lt _ hd1
    have heq_mod : (r % d + u₁) % d = (r % d + u₂) % d := hmod_d.trans hadd2.symm
    rcases le_total u₁ u₂ with hle | hge
    · have hdvd_u : d ∣ u₂ - u₁ := by
        have h := dvd_sub_of_mod_eq (Nat.add_le_add_left hle (r % d)) heq_mod
        rwa [Nat.add_sub_add_left] at h
      exact le_antisymm hle (Nat.le_of_sub_eq_zero (Nat.eq_zero_of_dvd_of_lt hdvd_u (lt_of_le_of_lt (Nat.sub_le _ _) hu2_lt)))
    · have hdvd_u : d ∣ u₁ - u₂ := by
        have h := dvd_sub_of_mod_eq (Nat.add_le_add_left hge (r % d)) heq_mod.symm
        rwa [Nat.add_sub_add_left] at h
      exact le_antisymm (Nat.le_of_sub_eq_zero (Nat.eq_zero_of_dvd_of_lt hdvd_u (lt_of_le_of_lt (Nat.sub_le _ _) hu1_lt))) hge
  -- Bijection between omcBilateralRadiusCoset (q * W_s) M and Bq ×ˢ omcBilateralRadiusCoset W_s M via r ↦ (r % q, r % W_s):
  have hmem_iff : ∀ r < q * W_s, r ∈ omcBilateralRadiusCoset (q * W_s) M ↔
      r % q ∈ Bq ∧ r % W_s ∈ omcBilateralRadiusCoset W_s M := by
    intro r hr_lt
    simp only [Bq, omcBilateralRadiusCoset, Finset.mem_filter, Finset.mem_range, hr_lt,
      Nat.mod_lt r hq.pos, Nat.mod_lt r hW1, true_and]
    rw [Nat.coprime_mul_iff_right, Nat.coprime_mul_iff_right]
    have hr_q := hrefl_mod_d hq1 (dvd_mul_right q W_s) r hr_lt
    have hr_W := hrefl_mod_d hW1 (dvd_mul_left W_s q) r hr_lt
    have hrefl_q : modularReflect q M (r % q) = modularReflect q M r := by unfold modularReflect; rw [Nat.mod_mod]
    have hrefl_W : modularReflect W_s M (r % W_s) = modularReflect W_s M r := by unfold modularReflect; rw [Nat.mod_mod]
    have hc1 : Nat.Coprime (modularReflect (q * W_s) M r) q ↔ Nat.Coprime (modularReflect q M (r % q)) q := by
      rw [← coprime_mod_iff hq1, hr_q, hrefl_q]
    have hc2 : Nat.Coprime (modularReflect (q * W_s) M r) W_s ↔ Nat.Coprime (modularReflect W_s M (r % W_s)) W_s := by
      rw [← coprime_mod_iff hW1, hr_W, hrefl_W]
    have hc3 : Nat.Coprime (M + r) q ↔ Nat.Coprime (M + r % q) q := by
      rw [← coprime_mod_iff hq1, ← coprime_mod_iff (x := M + r % q) hq1, Nat.add_mod, Nat.add_mod M (r % q), Nat.mod_mod]
    have hc4 : Nat.Coprime (M + r) W_s ↔ Nat.Coprime (M + r % W_s) W_s := by
      rw [← coprime_mod_iff hW1, ← coprime_mod_iff (x := M + r % W_s) hW1, Nat.add_mod, Nat.add_mod M (r % W_s), Nat.mod_mod]
    rw [hc1, hc2, hc3, hc4]
    tauto
  -- First prove full CRT bijection Finset.range (q * W_s) → Finset.range q ×ˢ Finset.range W_s:
  have hinj_range : Set.InjOn (fun r => (r % q, r % W_s)) (↑(Finset.range (q * W_s))) := by
    intro r₁ hr₁ r₂ hr₂ heq
    have h1 := Finset.mem_range.mp (Finset.mem_coe.mp hr₁)
    have h2 := Finset.mem_range.mp (Finset.mem_coe.mp hr₂)
    have eq_q : r₁ % q = r₂ % q := congrArg Prod.fst heq
    have eq_W : r₁ % W_s = r₂ % W_s := congrArg Prod.snd heq
    have sub_eq : ∀ {x y : ℕ}, x ≤ y → y < q * W_s → x % q = y % q → x % W_s = y % W_s → x = y := by
      intro x y hxy hy_lt eq1 eq2
      have hd_prod : q * W_s ∣ y - x :=
        hcop_qW.mul_dvd_of_dvd_of_dvd (dvd_sub_of_mod_eq hxy eq1) (dvd_sub_of_mod_eq hxy eq2)
      exact le_antisymm hxy (Nat.le_of_sub_eq_zero (Nat.eq_zero_of_dvd_of_lt hd_prod (lt_of_le_of_lt (Nat.sub_le _ _) hy_lt)))
    rcases le_total r₁ r₂ with hle | hge
    · exact sub_eq hle h2 eq_q eq_W
    · exact (sub_eq hge h1 eq_q.symm eq_W.symm).symm
  have him_range : (Finset.range (q * W_s)).image (fun r => (r % q, r % W_s)) = Finset.range q ×ˢ Finset.range W_s := by
    apply Finset.eq_of_subset_of_card_le
    · intro uv huv
      obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp huv
      exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt r hq.pos), Finset.mem_range.mpr (Nat.mod_lt r hW1)⟩
    · rw [Finset.card_image_of_injOn hinj_range, Finset.card_product, Finset.card_range, Finset.card_range, Finset.card_range]
  have him_sub : (omcBilateralRadiusCoset (q * W_s) M).image (fun r => (r % q, r % W_s)) =
      Bq ×ˢ omcBilateralRadiusCoset W_s M := by
    ext ⟨u, v⟩
    simp only [Finset.mem_image, Finset.mem_product]
    constructor
    · rintro ⟨r, hr_mem, heq⟩
      have hr_lt : r < q * W_s := Finset.mem_range.mp (Finset.mem_filter.mp hr_mem).1
      obtain ⟨hmq, hmW⟩ := (hmem_iff r hr_lt).mp hr_mem
      rw [Prod.mk.injEq] at heq
      exact ⟨heq.1 ▸ hmq, heq.2 ▸ hmW⟩
    · rintro ⟨hu, hv⟩
      have hu_lt : u < q := Finset.mem_range.mp (Finset.mem_filter.mp hu).1
      have hv_lt : v < W_s := Finset.mem_range.mp (Finset.mem_filter.mp hv).1
      have huv_mem : (u, v) ∈ (Finset.range (q * W_s)).image (fun r => (r % q, r % W_s)) := by
        rw [him_range]; exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr hu_lt, Finset.mem_range.mpr hv_lt⟩
      obtain ⟨r, hr_rg, heq⟩ := Finset.mem_image.mp huv_mem
      rw [Prod.mk.injEq] at heq
      refine ⟨r, (hmem_iff r (Finset.mem_range.mp hr_rg)).mpr ⟨heq.1.symm ▸ hu, heq.2.symm ▸ hv⟩,
        Prod.ext heq.1 heq.2⟩
  have hinj_sub : Set.InjOn (fun r => (r % q, r % W_s)) (↑(omcBilateralRadiusCoset (q * W_s) M)) :=
    hinj_range.mono fun r hr => Finset.mem_coe.mpr (Finset.mem_filter.mp (Finset.mem_coe.mp hr)).1
  rw [← Finset.card_product, ← him_sub, Finset.card_image_of_injOn hinj_sub]

/-- **`P(n+1)` Version 10 (`S1 R01-02` Theorem M09 — Shifted-Even Target `E + 2k` Strike-Phase Difference Law):** -/
theorem paired_shifted_target_strike_phase_diff_iff
    {q E k : ℕ} (L_0 W_s invW : ZMod q) (h_inv : W_s * invW = 1) :
    let j_L := (-L_0) * invW
    let j_U := (((E + 2 * k : ℕ) : ZMod q) - L_0) * invW
    j_U - j_L = ((E + 2 * k : ℕ) : ZMod q) * invW ∧
    (j_U = j_L ↔ q ∣ (E + 2 * k)) := by
  dsimp only
  have hdiff : (((E + 2 * k : ℕ) : ZMod q) - L_0) * invW - (-L_0) * invW =
      ((E + 2 * k : ℕ) : ZMod q) * invW := by ring
  refine ⟨hdiff, ?_⟩
  rw [← sub_eq_zero, hdiff, ← ZMod.natCast_eq_zero_iff]
  constructor
  · intro hz
    calc ((E + 2 * k : ℕ) : ZMod q)
        = ((E + 2 * k : ℕ) : ZMod q) * (W_s * invW) := by rw [h_inv, mul_one]
      _ = (((E + 2 * k : ℕ) : ZMod q) * invW) * W_s := by ring
      _ = 0 := by rw [hz, zero_mul]
  · intro hz; rw [hz, zero_mul]

/-- **Prime-Power Collision Hierarchy & Dual Prime-Power Prefix-Wheel Counts (`OMC` §6.8, `Composite-Modulus CRT` §§5–6):** -/
theorem primePower_collision_and_dual_wheel_counts
    {p e E : ℕ} (hp : Nat.Prime p) (he : 1 ≤ e) (hE : 1 ≤ E) :
    pairedRayClassCount (p ^ e) E = primePowerPairedRayCount p e E ∧
    (primePowerZeroAvoidCoset p e E).card = p ^ e - pairedRayClassCount (p ^ e) E ∧
    (primeSupportLiftedCoset p e E).card = p ^ (e - 1) * (p - pairedRayClassCount p E) := by
  have hdvd_iff : p ^ e ∣ E ↔ e ≤ eDepthExec E p := by
    obtain ⟨hd, hnd⟩ := eDepthExec_spec hE hp.two_le
    refine ⟨fun h => ?_, fun hle => (Nat.pow_dvd_pow p hle).trans hd⟩
    by_contra hgt
    exact hnd ((Nat.pow_dvd_pow p (Nat.succ_le_of_lt (Nat.lt_of_not_ge hgt))).trans h)
  have hp_pow_pos : 0 < p ^ e := pow_pos hp.pos e
  have hray_eq : pairedRayClassCount (p ^ e) E = primePowerPairedRayCount p e E := by
    unfold pairedRayClassCount primePowerPairedRayCount
    by_cases hd : p ^ e ∣ E
    · rw [ite_eq_left hd, ite_eq_left (hdvd_iff.mp hd)]
    · rw [ite_eq_right hd, ite_eq_right (mt hdvd_iff.mpr hd)]
  have hzero_card : ∀ (k : ℕ), 1 ≤ k →
      (primePowerZeroAvoidCoset p k E).card = p ^ k - pairedRayClassCount (p ^ k) E := by
    intro k hk1
    have hpk_pos : 0 < p ^ k := pow_pos hp.pos k
    have heq_set : primePowerZeroAvoidCoset p k E = Finset.range (p ^ k) \ {0, E % (p ^ k)} := by
      ext r; simp only [primePowerZeroAvoidCoset, Finset.mem_filter, Finset.mem_sdiff,
        Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hr_lt, h1, h2⟩
        rw [Nat.mod_eq_of_lt hr_lt] at h1 h2
        exact ⟨hr_lt, by rintro (rfl | rfl); exact h1 rfl; exact h2 rfl⟩
      · rintro ⟨hr_lt, hnot⟩
        push Not at hnot
        rw [Nat.mod_eq_of_lt hr_lt]
        exact ⟨hr_lt, hnot.1, hnot.2⟩
    rw [heq_set]
    unfold pairedRayClassCount
    by_cases hdk : p ^ k ∣ E
    · rw [ite_eq_left hdk, Nat.mod_eq_zero_of_dvd hdk]
      have hpair : ({0, 0} : Finset ℕ) = {0} := by simp
      have hsub : ({0} : Finset ℕ) ⊆ Finset.range (p ^ k) := fun x hx => by
        rw [Finset.mem_singleton.mp hx]; exact Finset.mem_range.mpr hpk_pos
      rw [hpair, Finset.card_sdiff_of_subset hsub, Finset.card_range, Finset.card_singleton]
    · rw [ite_eq_right hdk]
      have hne0 : 0 ≠ E % (p ^ k) := fun h => hdk (Nat.dvd_of_mod_eq_zero h.symm)
      have hsub : ({0, E % (p ^ k)} : Finset ℕ) ⊆ Finset.range (p ^ k) := fun x hx => by
        rcases Finset.mem_insert.mp hx with rfl | hx2
        · exact Finset.mem_range.mpr hpk_pos
        · rw [Finset.mem_singleton.mp hx2]; exact Finset.mem_range.mpr (Nat.mod_lt E hpk_pos)
      rw [Finset.card_sdiff_of_subset hsub, Finset.card_range, Finset.card_pair hne0]
  refine ⟨hray_eq, hzero_card e he, ?_⟩
  -- Part 3: primeSupportLiftedCoset p e E bijection with Finset.range (p ^ (e - 1)) ×ˢ primePowerZeroAvoidCoset p 1 E
  have hpow_split : p ^ e = p ^ (e - 1) * p := by
    conv_lhs => rw [← Nat.sub_add_cancel he, pow_succ]
  have hlift_im : primeSupportLiftedCoset p e E =
      (Finset.range (p ^ (e - 1)) ×ˢ primePowerZeroAvoidCoset p 1 E).image (fun qr => qr.1 * p + qr.2) := by
    ext r
    simp only [primeSupportLiftedCoset, primePowerZeroAvoidCoset, pow_one,
      Finset.mem_filter, Finset.mem_range, Finset.mem_image, Finset.mem_product]
    constructor
    · rintro ⟨hr_lt, h1, h2⟩
      refine ⟨(r / p, r % p), ⟨?_, ⟨Nat.mod_lt r hp.pos, by rwa [Nat.mod_mod], by rwa [Nat.mod_mod]⟩⟩, ?_⟩
      · exact (Nat.div_lt_iff_lt_mul hp.pos).mpr (hpow_split ▸ hr_lt)
      · rw [mul_comm]; exact Nat.div_add_mod r p
    · rintro ⟨⟨q_hi, r_lo⟩, ⟨hq_lt, hr_lt, h1, h2⟩, rfl⟩
      rw [Nat.mod_eq_of_lt hr_lt] at h1 h2
      have hmod_eq : (q_hi * p + r_lo) % p = r_lo := by
        rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr_lt]
      refine ⟨?_, by rwa [hmod_eq], by rwa [hmod_eq]⟩
      rw [hpow_split]
      have hq1 : q_hi + 1 ≤ p ^ (e - 1) := Nat.succ_le_of_lt hq_lt
      calc q_hi * p + r_lo < q_hi * p + p := Nat.add_lt_add_left hr_lt _
        _ = (q_hi + 1) * p := by ring
        _ ≤ p ^ (e - 1) * p := Nat.mul_le_mul_right p hq1
  have hinj_lift : Set.InjOn (fun qr : ℕ × ℕ => qr.1 * p + qr.2)
      (↑(Finset.range (p ^ (e - 1)) ×ˢ primePowerZeroAvoidCoset p 1 E)) := by
    rintro ⟨q₁, r₁⟩ h1 ⟨q₂, r₂⟩ h2 heq
    have hr1_lt : r₁ < p := by
      have hm := (Finset.mem_product.mp (Finset.mem_coe.mp h1)).2
      exact pow_one p ▸ Finset.mem_range.mp (Finset.mem_filter.mp hm).1
    have hr2_lt : r₂ < p := by
      have hm := (Finset.mem_product.mp (Finset.mem_coe.mp h2)).2
      exact pow_one p ▸ Finset.mem_range.mp (Finset.mem_filter.mp hm).1
    dsimp only at heq
    have hdiv := congrArg (· / p) heq
    have hmod := congrArg (· % p) heq
    rw [add_comm (q₁ * p), Nat.add_mul_div_right _ _ hp.pos, Nat.div_eq_zero_iff.mpr (Or.inr hr1_lt), zero_add,
        add_comm (q₂ * p), Nat.add_mul_div_right _ _ hp.pos, Nat.div_eq_zero_iff.mpr (Or.inr hr2_lt), zero_add] at hdiv
    rw [add_comm (q₁ * p), Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr1_lt,
        add_comm (q₂ * p), Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr2_lt] at hmod
    exact Prod.ext hdiv hmod
  rw [hlift_im, Finset.card_image_of_injOn hinj_lift, Finset.card_product, Finset.card_range,
    hzero_card 1 le_rfl, pow_one]

/-- **Generalized Composite-Modulus Wave `QRCoordinate` Compatibility, Rebase Shear & Paired-Ray Sign Law (`Composite-Modulus CRT` §§3–4, §7):** -/
theorem composite_qr_crt_compatibility_rebase_and_paired_rays
    {m n a b M q_wave : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) :
    let L := Nat.lcm m n
    let negM := fun d => (d - (M % d)) % d
    ((∃ x : ℕ, (Topologies.ModularTopologies.qrEncode x m).2 = a % m ∧
               (Topologies.ModularTopologies.qrEncode x n).2 = b % n) ↔
      AreModuliCompatible m a n b) ∧
    (AreModuliCompatible m a n b →
      ∃! r_ab : ℕ, r_ab < L ∧
        (∀ x : ℕ, ((Topologies.ModularTopologies.qrEncode x m).2 = a % m ∧
                   (Topologies.ModularTopologies.qrEncode x n).2 = b % n) ↔
          (Topologies.ModularTopologies.qrEncode x L).2 = r_ab) ∧
        ∀ h_lt : r_ab < L,
          let st : CompositeWaveQRState m n := ⟨q_wave, r_ab, h_lt⟩
          st.rebaseLeft = (q_wave * (L / m) + r_ab / m, a % m) ∧
          st.rebaseRight = (q_wave * (L / n) + r_ab / n, b % n)) ∧
    AreModuliCompatible m M n M ∧
    AreModuliCompatible m (negM m) n (negM n) ∧
    (AreModuliCompatible m M n (negM n) ↔ Nat.gcd m n ∣ 2 * M) := by
  dsimp only
  set g := Nat.gcd m n
  set L := Nat.lcm m n
  have hm_pos : 0 < m := by linarith
  have hn_pos : 0 < n := by linarith
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left n hm_pos
  have hL_pos : 0 < L := Nat.lcm_pos hm_pos hn_pos
  have hgm : g ∣ m := Nat.gcd_dvd_left m n
  have hgn : g ∣ n := Nat.gcd_dvd_right m n
  have hmL : m ∣ L := Nat.dvd_lcm_left m n
  have hnL : n ∣ L := Nat.dvd_lcm_right m n
  have hgL_prod : g * L = m * n := Nat.gcd_mul_lcm m n
  -- Finite pigeonhole construction of canonical slot r_ab < L from AreModuliCompatible m a n b:
  have hexists_slot : AreModuliCompatible m a n b →
      ∃ r_ab : ℕ, r_ab < L ∧ r_ab % m = a % m ∧ r_ab % n = b % n := by
    intro hcomp
    unfold AreModuliCompatible at hcomp
    change a % g = b % g at hcomp
    set ng := n / g
    set mg := m / g
    have hng_mul : g * ng = n := Nat.mul_div_cancel' hgn
    have hmg_mul : g * mg = m := Nat.mul_div_cancel' hgm
    have hng_pos : 0 < ng := by by_contra h0; rw [Nat.eq_zero_of_not_pos h0, mul_zero] at hng_mul; linarith
    have hcop_div : Nat.Coprime mg ng := Nat.coprime_div_gcd_div_gcd hg_pos
    have hL_eq : ng * m = L := by
      apply mul_left_cancel₀ hg_pos.ne'
      calc g * (ng * m) = m * (g * ng) := by ring
        _ = m * n := by rw [hng_mul]
        _ = g * L := hgL_prod.symm
    set a₀ := a % m
    have ha0_lt : a₀ < m := Nat.mod_lt a hm_pos
    -- Map k ∈ Finset.range ng to (a₀ + k * m) % n:
    set fn := fun k : ℕ => (a₀ + k * m) % n
    set S_rem := (Finset.range n).filter (fun y => y % g = a₀ % g)
    have hfn_in : ∀ k ∈ Finset.range ng, fn k ∈ S_rem := by
      intro k _
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hn_pos), ?_⟩
      dsimp only [fn]
      rw [Nat.mod_mod_of_dvd _ hgn, Nat.add_mod]
      obtain ⟨u, hu⟩ := hgm
      have hkm : k * m = (k * u) * g := by rw [hu]; ring
      rw [hkm, Nat.mul_mod_left, add_zero, Nat.mod_mod]
    have hfn_inj : Set.InjOn fn (↑(Finset.range ng)) := by
      intro k₁ hk₁ k₂ hk₂ heq
      have h1 := Finset.mem_range.mp (Finset.mem_coe.mp hk₁)
      have h2 := Finset.mem_range.mp (Finset.mem_coe.mp hk₂)
      dsimp only [fn] at heq
      have sub_eq : ∀ {u v : ℕ}, u ≤ v → v < ng → (a₀ + u * m) % n = (a₀ + v * m) % n → u = v := by
        intro u v huv hv_lt emod
        have hd_diff : n ∣ (v - u) * m := by
          have h := dvd_sub_of_mod_eq (Nat.add_le_add_left (Nat.mul_le_mul_right m huv) a₀) emod
          rwa [Nat.add_sub_add_left, ← Nat.sub_mul] at h
        obtain ⟨w, hw⟩ := hd_diff
        have hgw : ng ∣ (v - u) * mg := ⟨w, by
          apply mul_left_cancel₀ hg_pos.ne'
          calc g * ((v - u) * mg) = (v - u) * (g * mg) := by ring
            _ = (v - u) * m := by rw [hmg_mul]
            _ = n * w := hw
            _ = (g * ng) * w := by rw [hng_mul]
            _ = g * (ng * w) := by ring⟩
        have hng_dvd : ng ∣ v - u := hcop_div.symm.dvd_of_dvd_mul_right hgw
        exact le_antisymm huv (Nat.le_of_sub_eq_zero (Nat.eq_zero_of_dvd_of_lt hng_dvd (lt_of_le_of_lt (Nat.sub_le _ _) hv_lt)))
      rcases le_total k₁ k₂ with hle | hge
      · exact sub_eq hle h2 heq
      · exact (sub_eq hge h1 heq.symm).symm
    have hS_card : S_rem.card = ng := by
      have hS_im : S_rem = (Finset.range ng).image (fun j => a₀ % g + j * g) := by
        ext y; simp only [S_rem, Finset.mem_filter, Finset.mem_range, Finset.mem_image]
        constructor
        · rintro ⟨hy_lt, hy_mod⟩
          refine ⟨y / g, (Nat.div_lt_iff_lt_mul hg_pos).mpr (by rwa [mul_comm, hng_mul]), ?_⟩
          have hdm := Nat.div_add_mod y g
          rw [hy_mod] at hdm; linarith
        · rintro ⟨j, hj_lt, rfl⟩
          have hj1 : j + 1 ≤ ng := Nat.succ_le_of_lt hj_lt
          have hrg_lt : a₀ % g < g := Nat.mod_lt a₀ hg_pos
          refine ⟨?_, by rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hrg_lt]⟩
          calc a₀ % g + j * g < g + j * g := Nat.add_lt_add_right hrg_lt _
            _ = g * (j + 1) := by ring
            _ ≤ g * ng := Nat.mul_le_mul_left g hj1
            _ = n := hng_mul
      rw [hS_im, Finset.card_image_of_injective _ (fun j₁ j₂ h => mul_right_cancel₀ hg_pos.ne' (add_left_cancel h)), Finset.card_range]
    have him_eq : (Finset.range ng).image fn = S_rem :=
      Finset.eq_of_subset_of_card_le (fun z hz => by obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hz; exact hfn_in k hk)
        (by rw [Finset.card_image_of_injOn hfn_inj, Finset.card_range, hS_card])
    have hb_in : b % n ∈ S_rem := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt b hn_pos), ?_⟩
      rw [Nat.mod_mod_of_dvd _ hgn, ← hcomp, ← Nat.mod_mod_of_dvd a hgm]
    rw [← him_eq] at hb_in
    obtain ⟨k, hk, hfk⟩ := Finset.mem_image.mp hb_in
    have hk1 : k + 1 ≤ ng := Nat.succ_le_of_lt (Finset.mem_range.mp hk)
    refine ⟨a₀ + k * m, ?_, by rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ha0_lt], hfk⟩
    calc a₀ + k * m < m + k * m := Nat.add_lt_add_right ha0_lt _
      _ = (k + 1) * m := by ring
      _ ≤ ng * m := Nat.mul_le_mul_right m hk1
      _ = L := hL_eq
  -- Uniqueness helper modulo L = lcm m n:
  have hmod_L_iff : ∀ {r_ab : ℕ}, r_ab < L → r_ab % m = a % m → r_ab % n = b % n →
      ∀ x : ℕ, (x % m = a % m ∧ x % n = b % n) ↔ x % L = r_ab := by
    intro r_ab hr_lt hrm hrn x
    constructor
    · rintro ⟨hxm, hxn⟩
      have eq_m : x % m = r_ab % m := hxm.trans hrm.symm
      have eq_n : x % n = r_ab % n := hxn.trans hrn.symm
      have hL_dvd : ∀ {u v : ℕ}, u ≤ v → u % m = v % m → u % n = v % n → L ∣ v - u :=
        fun huv em en => Nat.lcm_dvd (dvd_sub_of_mod_eq huv em) (dvd_sub_of_mod_eq huv en)
      rcases le_total r_ab x with hle | hge
      · obtain ⟨q_d, hqd⟩ := hL_dvd hle eq_m.symm eq_n.symm
        have hx_eq : x = r_ab + q_d * L := by
          have := Nat.sub_add_cancel hle; linarith
        rw [hx_eq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr_lt]
      · obtain ⟨q_d, hqd⟩ := hL_dvd hge eq_m eq_n
        have hdiff_lt : r_ab - x < L := lt_of_le_of_lt (Nat.sub_le _ _) hr_lt
        have hz : r_ab - x = 0 := Nat.eq_zero_of_dvd_of_lt ⟨q_d, hqd⟩ hdiff_lt
        have heq_xr : x = r_ab := le_antisymm hge (Nat.le_of_sub_eq_zero hz)
        rw [heq_xr, Nat.mod_eq_of_lt hr_lt]
    · intro hxL
      refine ⟨?_, ?_⟩
      · rw [← Nat.mod_mod_of_dvd x hmL, hxL, hrm]
      · rw [← Nat.mod_mod_of_dvd x hnL, hxL, hrn]
  -- Part 1: compatibility iff
  have hpart1 : (∃ x : ℕ, (qrEncode x m).2 = a % m ∧ (qrEncode x n).2 = b % n) ↔ AreModuliCompatible m a n b := by
    unfold qrEncode AreModuliCompatible; dsimp only
    refine ⟨?_, fun hc => by obtain ⟨r_ab, _, h1, h2⟩ := hexists_slot hc; exact ⟨r_ab, h1, h2⟩⟩
    rintro ⟨x, hxm, hxn⟩
    change a % g = b % g
    rw [← Nat.mod_mod_of_dvd a hgm, ← hxm, Nat.mod_mod_of_dvd x hgm,
        ← Nat.mod_mod_of_dvd b hgn, ← hxn, Nat.mod_mod_of_dvd x hgn]
  -- Part 2: unique canonical slot + rebaseLeft/rebaseRight
  have hpart2 : AreModuliCompatible m a n b →
      ∃! r_ab : ℕ, r_ab < L ∧
        (∀ x : ℕ, ((qrEncode x m).2 = a % m ∧ (qrEncode x n).2 = b % n) ↔ (qrEncode x L).2 = r_ab) ∧
        ∀ h_lt : r_ab < L,
          let st : CompositeWaveQRState m n := ⟨q_wave, r_ab, h_lt⟩
          st.rebaseLeft = (q_wave * (L / m) + r_ab / m, a % m) ∧
          st.rebaseRight = (q_wave * (L / n) + r_ab / n, b % n) := by
    intro hcomp
    obtain ⟨r_ab, hr_lt, hrm, hrn⟩ := hexists_slot hcomp
    refine ⟨r_ab, ⟨hr_lt, fun x => hmod_L_iff hr_lt hrm hrn x, fun h_lt => ?_⟩, ?_⟩
    · dsimp only [CompositeWaveQRState.rebaseLeft, CompositeWaveQRState.rebaseRight, qrRebase, qrDecode, qrEncode]
      have hLm : m.lcm n = (L / m) * m := (Nat.div_mul_cancel hmL).symm
      have hLn : m.lcm n = (L / n) * n := (Nat.div_mul_cancel hnL).symm
      refine ⟨Prod.ext ?_ ?_, Prod.ext ?_ ?_⟩
      · conv_lhs => rw [hLm]
        rw [show q_wave * (L / m * m) + r_ab = r_ab + (q_wave * (L / m)) * m by ring,
          Nat.add_mul_div_right _ _ hm_pos, add_comm]
      · conv_lhs => rw [hLm]
        rw [show q_wave * (L / m * m) + r_ab = r_ab + (q_wave * (L / m)) * m by ring,
          Nat.add_mul_mod_self_right, hrm]
      · conv_lhs => rw [hLn]
        rw [show q_wave * (L / n * n) + r_ab = r_ab + (q_wave * (L / n)) * n by ring,
          Nat.add_mul_div_right _ _ hn_pos, add_comm]
      · conv_lhs => rw [hLn]
        rw [show q_wave * (L / n * n) + r_ab = r_ab + (q_wave * (L / n)) * n by ring,
          Nat.add_mul_mod_self_right, hrn]
    · rintro r' ⟨hr'_lt, hiff', _⟩
      have h1 := (hiff' r_ab).mp ⟨hrm, hrn⟩
      unfold qrEncode at h1; dsimp only at h1
      rw [Nat.mod_eq_of_lt hr_lt] at h1
      exact h1.symm
  -- Part 3: Same-side & Cross-side paired-ray compatibility
  have h_def_mod_g : ∀ {d : ℕ}, 1 ≤ d → g ∣ d → ((d - M % d) % d) % g = (g - M % g) % g := by
    intro d hd1 hgd
    -- Note (d - M % d) % d = omcDefect M d, and ((M + omcDefect M d) % g = 0):
    have hadd_d := (ReciprocityRules.ModularComplementRules.omcDefect_reconstruct_algebra_reciprocity_and_moments
      (N := M) (m := d) (a := 0) (b := 0) ∅ hd1).2.1
    unfold ReciprocityRules.ModularComplementRules.omcDefect at hadd_d
    set u := ((d - M % d) % d) % g
    have hu_lt : u < g := Nat.mod_lt _ hg_pos
    have hmod_g := congrArg (· % g) hadd_d
    rw [Nat.mod_mod_of_dvd _ hgd, Nat.zero_mod, Nat.add_mod, Nat.mod_mod_of_dvd M hgd] at hmod_g
    change (M % g + u) % g = 0 at hmod_g
    rcases eq_or_lt_of_le (Nat.zero_le (M % g)) with hz | hpos
    · rw [← hz, zero_add, Nat.mod_eq_of_lt hu_lt] at hmod_g
      rw [← hz, Nat.sub_zero, Nat.mod_self]; exact hmod_g
    · have hrg_lt : M % g < g := Nat.mod_lt M hg_pos
      have hsum_ge : g ≤ M % g + u := by
        by_contra hlt_g; rw [Nat.mod_eq_of_lt (Nat.lt_of_not_ge hlt_g)] at hmod_g; linarith
      have hsum_lt : M % g + u < 2 * g := by linarith
      obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero hmod_g
      have hsum_eq : M % g + u = g := by rcases k with _ | _ | k2 <;> nlinarith
      rw [Nat.mod_eq_of_lt (Nat.sub_lt hg_pos hpos)]
      exact Nat.eq_sub_of_add_eq' hsum_eq
  have hsame1 : AreModuliCompatible m M n M := rfl
  have hsame2 : AreModuliCompatible m ((m - M % m) % m) n ((n - M % n) % n) := by
    unfold AreModuliCompatible
    change ((m - M % m) % m) % g = ((n - M % n) % n) % g
    rw [h_def_mod_g (by linarith) hgm, h_def_mod_g (by linarith) hgn]
  have hcross : AreModuliCompatible m M n ((n - M % n) % n) ↔ g ∣ 2 * M := by
    unfold AreModuliCompatible
    change M % g = ((n - M % n) % n) % g ↔ g ∣ 2 * M
    rw [h_def_mod_g (by linarith) hgn, Nat.dvd_iff_mod_eq_zero]
    rcases eq_or_lt_of_le (Nat.zero_le (M % g)) with hz | hpos
    · rw [← hz, Nat.sub_zero, Nat.mod_self]
      exact ⟨fun _ => by rw [two_mul, Nat.add_mod, ← hz]; simp, fun _ => rfl⟩
    · have hrg_lt : M % g < g := Nat.mod_lt M hg_pos
      rw [Nat.mod_eq_of_lt (Nat.sub_lt hg_pos hpos)]
      constructor
      · intro heq
        have h2 : 2 * (M % g) = 1 * g := by have := Nat.sub_add_cancel hrg_lt.le; linarith
        have h2M : (2 * M) % g = (2 * (M % g)) % g := by
          rw [Nat.mul_mod 2 M, Nat.mul_mod 2 (M % g), Nat.mod_mod]
        rw [h2M, h2, Nat.mul_mod_left]
      · intro hz2
        rw [two_mul, Nat.add_mod] at hz2
        have hsum_ge : g ≤ M % g + M % g := by
          by_contra hlt_g; rw [Nat.mod_eq_of_lt (Nat.lt_of_not_ge hlt_g)] at hz2; linarith
        have hsum_lt : M % g + M % g < 2 * g := by linarith
        obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero hz2
        have hsum_eq : M % g + M % g = g := by rcases k with _ | _ | k2 <;> nlinarith
        exact (Nat.eq_sub_of_add_eq' hsum_eq)
  exact ⟨hpart1, hpart2, hsame1, hsame2, hcross⟩

/-- **Owner/Coset Compatibility, First-Owner Primorial Count & Lighthouse Constant-Defect Diagonal Shear (`Complementary-Defect OMC` §8, `Composite-Modulus CRT` §§16–17):** -/
theorem owner_coset_and_lighthouse_diagonal_defect_shear
    {p m a A X Q : ℕ} (hp : Nat.Prime p) (hm1 : 1 ≤ m) :
    ((∃ N : ℕ, LimitsAndBounds.CompositeKnowledgeRules.IsProperComposite N ∧
               LimitsAndBounds.LPFownershipRules.lpfOf N = p ∧
               (Topologies.ModularTopologies.qrEncode N m).2 = a % m) ↔
      (Nat.gcd p m ∣ a ∧ ∀ q : ℕ, Nat.Prime q → q < p → q ∣ m → ¬ (q ∣ a))) ∧
    (firstOwnerPrimorialCoset p).card =
      (∏ q ∈ (Finset.Ico 2 p).filter Nat.Prime, (q - 1)) ∧
    (m ∣ A → p < m →
      Topologies.ModularTopologies.qrEncode (Topologies.CoordinateGridTopology.diagX A p m) m = (A / m, m - p) ∧
      ReciprocityRules.ModularComplementRules.omcDefect (Topologies.CoordinateGridTopology.diagX A p m) m = p) ∧
    (1 ≤ Q → X / m = Q → (X + 1) / (m + 1) = Q →
      ReciprocityRules.ModularComplementRules.omcDefect (X + 1) (m + 1) = (m + Q - (X % m)) % (m + 1)) := by
  -- Part 1: First-owner + coset compatibility
  have hpart1 : (∃ N : ℕ, LimitsAndBounds.CompositeKnowledgeRules.IsProperComposite N ∧
      LimitsAndBounds.LPFownershipRules.lpfOf N = p ∧ (qrEncode N m).2 = a % m) ↔
      (Nat.gcd p m ∣ a ∧ ∀ q : ℕ, Nat.Prime q → q < p → q ∣ m → ¬ (q ∣ a)) := by
    unfold qrEncode; dsimp only
    constructor
    · rintro ⟨N, _, hlpf, hmod⟩
      have hp_dvd_N : p ∣ N := hlpf ▸ Nat.minFac_dvd N
      have hgcd_dvd_N : Nat.gcd p m ∣ N := dvd_trans (Nat.gcd_dvd_left p m) hp_dvd_N
      have hgcd_dvd_m : Nat.gcd p m ∣ m := Nat.gcd_dvd_right p m
      have hgcd_dvd_a : Nat.gcd p m ∣ a := by
        have hdm_a := Nat.div_add_mod a m
        have hdm_N := Nat.div_add_mod N m
        rw [hmod] at hdm_N
        have hd_rem : Nat.gcd p m ∣ a % m := by
          have ha_rem : a % m = N - m * (N / m) := Nat.eq_sub_of_add_eq' hdm_N
          rw [ha_rem]
          exact Nat.dvd_sub hgcd_dvd_N (dvd_mul_of_dvd_left hgcd_dvd_m _)
        rw [← hdm_a]
        exact dvd_add (dvd_mul_of_dvd_left hgcd_dvd_m _) hd_rem
      refine ⟨hgcd_dvd_a, fun q hq_pr hqp hqm hqa => ?_⟩
      have hqN : q ∣ N := by
        have hdm_a := Nat.div_add_mod a m
        have hdm_N := Nat.div_add_mod N m
        rw [← hmod] at hdm_a
        have hd_rem : q ∣ N % m := by
          have hrem : N % m = a - m * (a / m) := Nat.eq_sub_of_add_eq' hdm_a
          rw [hrem]; exact Nat.dvd_sub hqa (dvd_mul_of_dvd_left hqm _)
        rw [← hdm_N]; exact dvd_add (dvd_mul_of_dvd_left hqm _) hd_rem
      have hp_le_q : p ≤ q := hlpf ▸ Nat.minFac_le_of_dvd hq_pr.two_le hqN
      linarith
    · rintro ⟨hgcd_a, hno_small⟩
      rcases eq_or_lt_of_le hm1 with rfl | hm2
      · -- m = 1: N = p * p works directly!
        refine ⟨p * p, ⟨by nlinarith [hp.two_le], ?_⟩, ?_, by rw [Nat.mod_one, Nat.mod_one]⟩
        · exact (LimitsAndBounds.CompositeKnowledgeRules.not_prime_of_proper_product
            (p - 2) (p - 2) (by rw [Nat.sub_add_cancel hp.two_le])).2
        · exact (LimitsAndBounds.GPFownershipRules.minFac_and_gpfOf_semiprime hp hp le_rfl).1
      · -- 2 ≤ m: split primes q < p into divisors vs non-divisors of m
        have hm2' : 2 ≤ m := hm2
        set S_out := ((Finset.Ico 2 p).filter Nat.Prime).filter (fun q => ¬ (q ∣ m))
        set P_out := ∏ q ∈ S_out, q
        have hP_pos : 1 ≤ P_out := Nat.succ_le_of_lt (Finset.prod_pos fun q hq =>
          Nat.Prime.pos (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2)
        have hcop_m_P : Nat.Coprime m P_out := Nat.coprime_prod_right_iff.mpr fun q hq => by
          obtain ⟨hq_in, hq_nm⟩ := Finset.mem_filter.mp hq
          exact ((Finset.mem_filter.mp hq_in).2.coprime_iff_not_dvd.mpr hq_nm).symm
        by_cases hpm : p ∣ m
        · -- Case A: p ∣ m (so gcd p m = p, hence p ∣ a)
          have hp_a : p ∣ a := by rwa [Nat.gcd_eq_left hpm] at hgcd_a
          -- Subcase P_out = 1 vs 2 ≤ P_out:
          rcases eq_or_lt_of_le hP_pos with hP1 | hP2
          · -- P_out = 1 means S_out = ∅ (all primes < p divide m)!
            have hS_empty : S_out = ∅ := by
              rw [Finset.eq_empty_iff_forall_notMem]
              intro q hq
              have hq2 : 2 ≤ q := (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2.two_le
              have hq_le_P : q ≤ P_out := Finset.single_le_prod (fun x hx =>
                Nat.succ_le_of_lt (Nat.Prime.pos (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2)) hq
              linarith
            set N := a % m + p * p * m
            have hN_mod : N % m = a % m := by
              dsimp only [N]; rw [Nat.add_mul_mod_self_right, Nat.mod_mod]
            have hp_N : p ∣ N := by
              have hdm := Nat.div_add_mod a m
              have hp_rem : p ∣ a % m := by
                have hr_eq : a % m = a - m * (a / m) := Nat.eq_sub_of_add_eq' hdm
                rw [hr_eq]; exact Nat.dvd_sub hp_a (dvd_mul_of_dvd_left hpm _)
              exact dvd_add hp_rem (dvd_mul_of_dvd_right hpm _)
            have hN_gt_p : p * p ≤ N := le_add_of_le_right (Nat.le_mul_of_pos_right _ (by linarith))
            have hN_comp : LimitsAndBounds.CompositeKnowledgeRules.IsProperComposite N := by
              refine ⟨by nlinarith [hp.two_le], fun hNp => ?_⟩
              have hNp_nat : Nat.Prime N := hNp
              rcases hNp_nat.eq_one_or_self_of_dvd p hp_N with rfl | hself <;> nlinarith [hp.two_le]
            refine ⟨N, hN_comp, ?_, hN_mod⟩
            apply le_antisymm (Nat.minFac_le_of_dvd hp.two_le hp_N)
            by_contra hlt_p
            have hm_pr : Nat.Prime N.minFac := Nat.minFac_prime (by nlinarith [hp.two_le])
            have hm_in : N.minFac ∈ (Finset.Ico 2 p).filter Nat.Prime :=
              Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hm_pr.two_le, Nat.lt_of_not_ge hlt_p⟩, hm_pr⟩
            have hqm : N.minFac ∣ m := by
              by_contra hnm
              have hin : N.minFac ∈ S_out := Finset.mem_filter.mpr ⟨hm_in, hnm⟩
              rw [hS_empty] at hin; exact Finset.notMem_empty _ hin
            have hqa : N.minFac ∣ a := by
              have hdm_a := Nat.div_add_mod a m; have hdm_N := Nat.div_add_mod N m
              rw [hN_mod] at hdm_N
              have hr : N.minFac ∣ a % m := by
                have := Nat.eq_sub_of_add_eq' hdm_N
                rw [this]; exact Nat.dvd_sub (Nat.minFac_dvd N) (dvd_mul_of_dvd_left hqm _)
              rw [← hdm_a]; exact dvd_add (dvd_mul_of_dvd_left hqm _) hr
            exact hno_small N.minFac hm_pr (Nat.lt_of_not_ge hlt_p) hqm hqa
          · -- 2 ≤ P_out: use composite_qr_crt on m and P_out
            have hcompat : AreModuliCompatible m a P_out 1 := by
              unfold AreModuliCompatible; rw [hcop_m_P.gcd_eq_one, Nat.mod_one, Nat.mod_one]
            obtain ⟨r₀, ⟨hr0_lt, hiff0, _⟩, _⟩ :=
              (composite_qr_crt_compatibility_rebase_and_paired_rays (a := a) (b := 1) (M := 0) (q_wave := 0) hm2' hP2).2.1 hcompat
            obtain ⟨hr0_m, hr0_P⟩ := (hiff0 r₀).mpr (by unfold qrEncode; dsimp only; exact Nat.mod_eq_of_lt hr0_lt)
            unfold qrEncode at hr0_m hr0_P; dsimp only at hr0_m hr0_P
            set N := r₀ + p * p * P_out * m
            have hN_mod_m : N % m = a % m := by dsimp only [N]; rw [Nat.add_mul_mod_self_right, hr0_m]
            have hN_mod_P : N % P_out = 1 % P_out := by
              dsimp only [N]
              rw [show r₀ + p * p * P_out * m = r₀ + (p * p * m) * P_out by ring,
                Nat.add_mul_mod_self_right, hr0_P]
            have hp_N : p ∣ N := by
              have hdm_a := Nat.div_add_mod a m; have hdm_N := Nat.div_add_mod N m
              rw [← hN_mod_m] at hdm_a
              have hr : p ∣ N % m := by
                have := Nat.eq_sub_of_add_eq' hdm_a
                rw [this]; exact Nat.dvd_sub hp_a (dvd_mul_of_dvd_left hpm _)
              rw [← hdm_N]; exact dvd_add (dvd_mul_of_dvd_left hpm _) hr
            have hpp : p * p ≤ N := le_add_of_le_right
              (Nat.le_mul_of_pos_right _ (by linarith) |>.trans (Nat.le_mul_of_pos_right _ (by linarith)))
            have hN_comp : LimitsAndBounds.CompositeKnowledgeRules.IsProperComposite N := by
              refine ⟨by nlinarith [hp.two_le], fun hNp => ?_⟩
              have hNp_nat : Nat.Prime N := hNp
              rcases hNp_nat.eq_one_or_self_of_dvd p hp_N with rfl | hself <;> nlinarith [hp.two_le]
            refine ⟨N, hN_comp, ?_, hN_mod_m⟩
            apply le_antisymm (Nat.minFac_le_of_dvd hp.two_le hp_N)
            by_contra hlt_p
            have hm_pr : Nat.Prime N.minFac := Nat.minFac_prime (by nlinarith [hp.two_le])
            by_cases hqm : N.minFac ∣ m
            · have hqa : N.minFac ∣ a := by
                have hdm_a := Nat.div_add_mod a m; have hdm_N := Nat.div_add_mod N m
                rw [hN_mod_m] at hdm_N
                have hr : N.minFac ∣ a % m := by
                  have := Nat.eq_sub_of_add_eq' hdm_N
                  rw [this]; exact Nat.dvd_sub (Nat.minFac_dvd N) (dvd_mul_of_dvd_left hqm _)
                rw [← hdm_a]; exact dvd_add (dvd_mul_of_dvd_left hqm _) hr
              exact hno_small N.minFac hm_pr (Nat.lt_of_not_ge hlt_p) hqm hqa
            · have hin_S : N.minFac ∈ S_out := Finset.mem_filter.mpr
                ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hm_pr.two_le, Nat.lt_of_not_ge hlt_p⟩, hm_pr⟩, hqm⟩
              have hd_P : N.minFac ∣ P_out := Finset.dvd_prod_of_mem _ hin_S
              have h0_mod : N % N.minFac = 0 := Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd N)
              rw [← Nat.mod_mod_of_dvd N hd_P, hN_mod_P, Nat.mod_eq_of_lt (by linarith : 1 < P_out),
                Nat.mod_eq_of_lt hm_pr.one_lt] at h0_mod
              norm_num at h0_mod
        · -- Case B: ¬ p ∣ m (so Nat.Coprime m (p * P_out))
          have hcop_mp : Nat.Coprime m p := (hp.coprime_iff_not_dvd.mpr hpm).symm
          have hcop_m_pP : Nat.Coprime m (p * P_out) := hcop_mp.mul_right hcop_m_P
          have hpP_ge2 : 2 ≤ p * P_out := by nlinarith [hp.two_le]
          have hcompat : AreModuliCompatible m a (p * P_out) p := by
            unfold AreModuliCompatible; rw [hcop_m_pP.gcd_eq_one, Nat.mod_one, Nat.mod_one]
          obtain ⟨r₀, ⟨hr0_lt, hiff0, _⟩, _⟩ :=
            (composite_qr_crt_compatibility_rebase_and_paired_rays (a := a) (b := p) (M := 0) (q_wave := 0) hm2' hpP_ge2).2.1 hcompat
          obtain ⟨hr0_m, hr0_pP⟩ := (hiff0 r₀).mpr (by unfold qrEncode; dsimp only; exact Nat.mod_eq_of_lt hr0_lt)
          unfold qrEncode at hr0_m hr0_pP; dsimp only at hr0_m hr0_pP
          set N := r₀ + p * p * (p * P_out) * m
          have hN_mod_m : N % m = a % m := by dsimp only [N]; rw [Nat.add_mul_mod_self_right, hr0_m]
          have hN_mod_pP : N % (p * P_out) = p % (p * P_out) := by
            dsimp only [N]
            rw [show r₀ + p * p * (p * P_out) * m = r₀ + (p * p * m) * (p * P_out) by ring,
              Nat.add_mul_mod_self_right, hr0_pP]
          have hp_N : p ∣ N := by
            rw [Nat.dvd_iff_mod_eq_zero, ← Nat.mod_mod_of_dvd N (dvd_mul_right p P_out),
              hN_mod_pP, Nat.mod_mod_of_dvd _ (dvd_mul_right p P_out), Nat.mod_self]
          have hpp2 : p * p ≤ N := le_add_of_le_right
            (Nat.le_mul_of_pos_right _ (by linarith : 0 < p * P_out) |>.trans
              (Nat.le_mul_of_pos_right _ (by linarith)))
          have hN_comp : LimitsAndBounds.CompositeKnowledgeRules.IsProperComposite N := by
            refine ⟨by nlinarith [hp.two_le], fun hNp => ?_⟩
            rcases hNp.eq_one_or_self_of_dvd p hp_N with rfl | hself <;> nlinarith [hp.two_le]
          refine ⟨N, hN_comp, ?_, hN_mod_m⟩
          apply le_antisymm (Nat.minFac_le_of_dvd hp.two_le hp_N)
          by_contra hlt_p
          have hm_pr : Nat.Prime N.minFac := Nat.minFac_prime (by nlinarith [hp.two_le])
          by_cases hqm : N.minFac ∣ m
          · have hqa : N.minFac ∣ a := by
              have hdm_a := Nat.div_add_mod a m; have hdm_N := Nat.div_add_mod N m
              rw [hN_mod_m] at hdm_N
              have hr : N.minFac ∣ a % m := by
                have := Nat.eq_sub_of_add_eq' hdm_N
                rw [this]; exact Nat.dvd_sub (Nat.minFac_dvd N) (dvd_mul_of_dvd_left hqm _)
              rw [← hdm_a]; exact dvd_add (dvd_mul_of_dvd_left hqm _) hr
            exact hno_small N.minFac hm_pr (Nat.lt_of_not_ge hlt_p) hqm hqa
          · have hin_S : N.minFac ∈ S_out := Finset.mem_filter.mpr
              ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hm_pr.two_le, Nat.lt_of_not_ge hlt_p⟩, hm_pr⟩, hqm⟩
            have hd_pP : N.minFac ∣ p * P_out := dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hin_S) p
            have h0_mod : N % N.minFac = 0 := Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd N)
            rw [← Nat.mod_mod_of_dvd N hd_pP, hN_mod_pP, Nat.mod_mod_of_dvd p hd_pP] at h0_mod
            rcases hp.eq_one_or_self_of_dvd _ (Nat.dvd_of_mod_eq_zero h0_mod) with h1 | hself <;> linarith [hm_pr.two_le]
  -- Part 2: firstOwnerPrimorialCoset p cardinality
  have hpart2 : (firstOwnerPrimorialCoset p).card = ∏ q ∈ (Finset.Ico 2 p).filter Nat.Prime, (q - 1) := by
    set S_lt := (Finset.Ico 2 p).filter Nat.Prime
    set P_lt := ∏ q ∈ S_lt, q
    have hP_lt_pos : 1 ≤ P_lt := Nat.succ_le_of_lt (Finset.prod_pos fun q hq =>
      Nat.Prime.pos (Finset.mem_filter.mp hq).2)
    have hderiv_eq : PrimePulseGenerator.FactorialPrimorialGeneratorSource.derivedGeneratorFinset p = insert p S_lt := by
      ext q
      rw [PrimePulseGenerator.FactorialPrimorialGeneratorSource.mem_derivedGeneratorFinset_iff_prime]
      simp only [S_lt, Finset.mem_insert, Finset.mem_filter, Finset.mem_Ico]
      constructor
      · rintro ⟨hqp, hq_pr⟩
        exact (eq_or_lt_of_le hqp).elim (fun h => Or.inl h) fun hlt => Or.inr ⟨⟨hq_pr.two_le, hlt⟩, hq_pr⟩
      · rintro (rfl | ⟨⟨_, hlt⟩, hq_pr⟩)
        · exact ⟨le_rfl, hp⟩
        · exact ⟨hlt.le, hq_pr⟩
    have hp_not_S : p ∉ S_lt := fun hm => (Finset.mem_Ico.mp (Finset.mem_filter.mp hm).1).2.false
    have hP_p_eq : PrimePulseGenerator.FactorialPrimorialGeneratorSource.primorialUpTo p = p * P_lt := by
      unfold PrimePulseGenerator.FactorialPrimorialGeneratorSource.primorialUpTo
      rw [hderiv_eq, Finset.prod_insert hp_not_S]
    -- Bijection u ↦ p * u from unitResidueFinset P_lt onto firstOwnerPrimorialCoset p:
    have him_cos : firstOwnerPrimorialCoset p = (unitResidueFinset P_lt).image (p * ·) := by
      ext r
      unfold firstOwnerPrimorialCoset unitResidueFinset
      rw [hP_p_eq]
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
      constructor
      · rintro ⟨hr_lt, ⟨u, rfl⟩, hno_q⟩
        refine ⟨u, ⟨lt_of_mul_lt_mul_left hr_lt (Nat.zero_le p), ?_⟩, rfl⟩
        apply Nat.coprime_prod_right_iff.mpr
        intro q hq_in
        obtain ⟨hq_ico, hq_pr⟩ := Finset.mem_filter.mp hq_in
        exact (hq_pr.coprime_iff_not_dvd.mpr fun hqu =>
          hno_q q hq_pr (Finset.mem_Ico.mp hq_ico).2 (dvd_mul_of_dvd_right hqu p)).symm
      · rintro ⟨u, ⟨hu_lt, hu_cop⟩, rfl⟩
        refine ⟨Nat.mul_lt_mul_of_pos_left hu_lt hp.pos, ⟨u, rfl⟩, fun q hq_pr hqp hq_pu => ?_⟩
        rcases hq_pr.dvd_mul.mp hq_pu with hqp_dvd | hqu_dvd
        · rcases hp.eq_one_or_self_of_dvd q hqp_dvd with rfl | rfl <;> linarith [hq_pr.two_le]
        · have hq_in : q ∈ S_lt := Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hq_pr.two_le, hqp⟩, hq_pr⟩
          exact hq_pr.coprime_iff_not_dvd.mp (hu_cop.coprime_dvd_right (Finset.dvd_prod_of_mem _ hq_in)).symm hqu_dvd
    rw [him_cos, Finset.card_image_of_injective _ (fun _ _ h => mul_left_cancel₀ hp.ne_zero h),
      FlickerWaveform.PrefixCoset_Definition.unitResidueFinset_card_eq_totient]
    -- Compute totient (∏ q ∈ S_lt, q) = ∏ q ∈ S_lt, (q - 1) by Finset induction:
    have htot_prod : ∀ T : Finset ℕ, (∀ q ∈ T, Nat.Prime q) →
        Nat.totient (∏ q ∈ T, q) = ∏ q ∈ T, (q - 1) := by
      intro T hT
      induction T using Finset.cons_induction with
      | empty => simp
      | cons q s hqs ih =>
        rw [Finset.prod_cons, Finset.prod_cons]
        have hq_pr : Nat.Prime q := hT q (Finset.mem_cons_self q s)
        have hs_pr : ∀ x ∈ s, Nat.Prime x := fun x hx => hT x (Finset.mem_cons_of_mem hx)
        have hcop_qs : Nat.Coprime q (∏ x ∈ s, x) := Nat.coprime_prod_right_iff.mpr fun x hx =>
          hq_pr.coprime_iff_not_dvd.mpr fun hd =>
            hqs (((Nat.prime_dvd_prime_iff_eq hq_pr (hs_pr x hx)).mp hd) ▸ hx)
        rw [Nat.totient_mul hcop_qs, Nat.totient_prime hq_pr, ih hs_pr]
    exact htot_prod S_lt fun q hq => (Finset.mem_filter.mp hq).2
  -- Part 3: Lighthouse constant-defect diagonal shear
  have hpart3 : m ∣ A → p < m →
      qrEncode (Topologies.CoordinateGridTopology.diagX A p m) m = (A / m, m - p) ∧
      ReciprocityRules.ModularComplementRules.omcDefect (Topologies.CoordinateGridTopology.diagX A p m) m = p := by
    intro hmA hpm
    unfold Topologies.CoordinateGridTopology.diagX qrEncode ReciprocityRules.ModularComplementRules.omcDefect
    have hA_eq : A = (A / m) * m := (Nat.div_mul_cancel hmA).symm
    have hmp_lt : m - p < m := Nat.sub_lt (lt_trans hp.pos hpm) hp.pos
    have hrew : A + (m - p) = (m - p) + (A / m) * m :=
      (congrArg (· + (m - p)) hA_eq).trans (add_comm _ _)
    have hdiv : (A + (m - p)) / m = A / m := by
      rw [hrew, Nat.add_mul_div_right _ _ hm1, Nat.div_eq_zero_iff.mpr (Or.inr hmp_lt), zero_add]
    have hmod : (A + (m - p)) % m = m - p := by
      rw [hrew, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hmp_lt]
    refine ⟨Prod.ext hdiv hmod, ?_⟩
    rw [hmod, Nat.sub_sub_self hpm.le, Nat.mod_eq_of_lt hpm]
  -- Part 4: Retained quotient-band diagonal defect shear
  have hpart4 : 1 ≤ Q → X / m = Q → (X + 1) / (m + 1) = Q →
      ReciprocityRules.ModularComplementRules.omcDefect (X + 1) (m + 1) = (m + Q - (X % m)) % (m + 1) := by
    intro hQ1 hlo hhi
    have hshear := Topologies.CoordinateGridTopology.diagonal_quotient_band_shear_step hm1 hQ1 hlo hhi
    unfold ReciprocityRules.ModularComplementRules.omcDefect
    have hlt_m1 : (X + 1) % (m + 1) < m + 1 := Nat.mod_lt _ (Nat.succ_pos m)
    have hsub_eq : m + 1 - (X + 1) % (m + 1) = m + Q - X % m := by
      apply Nat.eq_sub_of_add_eq
      have h1 := Nat.sub_add_cancel hlt_m1.le
      have h2 := Nat.sub_add_cancel hQ1
      linarith
    rw [hsub_eq]
  exact ⟨hpart1, hpart2, hpart3, hpart4⟩

end

end ExactFlickerTheorem.Operations.OMC.OMCsubgroupDefinitions
