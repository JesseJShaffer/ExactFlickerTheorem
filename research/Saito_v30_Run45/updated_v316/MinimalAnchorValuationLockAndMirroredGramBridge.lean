module

public import FTDM_Orthogonal_WaveModulator.BurauGapRepresentation
public import FlickerWaveform.EuclideanAnchorBridge
public import LimitsAndBounds.PrimeGaps.FAPAPrimorialContinuationAndValuationBridge
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

set_option autoImplicit false
namespace ExactFlickerTheorem.LimitsAndBounds.PrimeGaps.MinimalAnchorValuationLockAndMirroredGramBridge
open FTDM_Orthogonal_WaveModulator.BurauGapRepresentation
open FlickerWaveform.EuclideanAnchorBridge
open LimitsAndBounds.PrimeGaps.FAPAPrimorialContinuationAndValuationBridge
open scoped BigOperators
@[expose] public section

/-! # Minimal Valuation-Lock Anchor, K-orial Lock & Mirrored Valuation Gram Bridge (`#167`, Pillar 33)
Pure discrete `ℕ / ℤ / ℚ` canonical Stage-6 spine module (`LAW-4` & `LAW-5` clean):
1. Arbitrary-carrier unilateral & mirrored bilateral valuation Gram receiver (`R44-LEAN-01` + Saito `v29`);
2. Minimal valuation-lock anchor `minimalLockAnchor H B = primorialProd H * lcmRange B` (`#151` weld),
   exact divisibility minimality converse, K-orial uniform lock (`2B ≤ L`), and sharp `120` control;
3. Recursive prefix sufficiency (`x < A * A`) and pure-`ℚ` discrete rational telescoping finite tail. -/

/-! ## Section 1: Arbitrary-Carrier Unilateral & Mirrored Bilateral Valuation Gram Receiver -/
def maskedDepthCount (S : Finset ℤ) (p k : ℕ) : ℤ := ∑ x ∈ S, depthPulse p k x
def maskedDelta (S : Finset ℤ) (p k : ℕ) : ℤ := (p : ℤ) * maskedDepthCount S p (k + 1) - maskedDepthCount S p k
def maskedEvenStrict (S : Finset ℤ) (p m : ℕ) : ℤ :=
  ∑ x ∈ S, ∑ i ∈ Finset.range m, (depthPulse p (2 * i + 2) x - depthPulse p (2 * i + 3) x)
theorem maskedDelta_eq_band_sum (S : Finset ℤ) (p k : ℕ) : maskedDelta S p k = ∑ x ∈ S, depthBand p k x := by
  unfold maskedDelta maskedDepthCount depthBand; rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
theorem masked_depthBand_gram_offdiag (S : Finset ℤ) (p k l : ℕ) (h : k < l) :
    (∑ x ∈ S, depthBand p k x * depthBand p l x) = ((p : ℤ) - 1) * maskedDelta S p l := by
  calc _ = ∑ x ∈ S, ((p : ℤ) - 1) * depthBand p l x := Finset.sum_congr rfl fun x _ => depthBand_mul_of_lt p x h
    _ = _ := by rw [← Finset.mul_sum, ← maskedDelta_eq_band_sum]
theorem masked_depthBand_gram_diag (S : Finset ℤ) (p k : ℕ) :
    (∑ x ∈ S, depthBand p k x * depthBand p k x) =
      ((p : ℤ) - 1) * maskedDepthCount S p k + ((p : ℤ) - 2) * maskedDelta S p k := by
  calc _ = ∑ x ∈ S, ((p : ℤ) * ((p : ℤ) - 2) * depthPulse p (k + 1) x + depthPulse p k x) :=
        Finset.sum_congr rfl fun _ _ => by rw [← pow_two, depthBand_sq]
    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum]; unfold maskedDelta maskedDepthCount; ring
theorem pointwise_primeEX_even_valuation_depthBand_telescope (p m : ℕ) (x : ℤ) :
    ((p : ℤ) + 1) * (∑ i ∈ Finset.range m, (depthPulse p (2 * i + 2) x - depthPulse p (2 * i + 3) x)) =
    depthPulse p 1 x - depthPulse p (2 * m + 1) x +
      ∑ i ∈ Finset.range m, (depthBand p (2 * i + 1) x - depthBand p (2 * i + 2) x) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, mul_add, ih, show 2 * (m + 1) + 1 = 2 * m + 3 by ring]
    unfold depthBand; rw [show 2 * m + 1 + 1 = 2 * m + 2 by ring, show 2 * m + 2 + 1 = 2 * m + 3 by ring]; ring
theorem masked_primeEX_even_valuation_imbalance (S : Finset ℤ) (p m : ℕ) :
    ((p : ℤ) + 1) * maskedEvenStrict S p m =
      maskedDepthCount S p 1 - maskedDepthCount S p (2 * m + 1) +
        ∑ i ∈ Finset.range m, (maskedDelta S p (2 * i + 1) - maskedDelta S p (2 * i + 2)) := by
  have hs : (∑ x ∈ S, ∑ i ∈ Finset.range m, (depthBand p (2 * i + 1) x - depthBand p (2 * i + 2) x)) =
      ∑ i ∈ Finset.range m, (maskedDelta S p (2 * i + 1) - maskedDelta S p (2 * i + 2)) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => by rw [Finset.sum_sub_distrib, ← maskedDelta_eq_band_sum, ← maskedDelta_eq_band_sum]
  unfold maskedEvenStrict; rw [Finset.mul_sum]
  calc _ = ∑ x ∈ S, (depthPulse p 1 x - depthPulse p (2 * m + 1) x +
          ∑ i ∈ Finset.range m, (depthBand p (2 * i + 1) x - depthBand p (2 * i + 2) x)) :=
        Finset.sum_congr rfl fun x _ => pointwise_primeEX_even_valuation_depthBand_telescope p m x
    _ = _ := by unfold maskedDepthCount; rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, hs]
def mirroredJointPulse (S : Finset ℤ) (E : ℤ) (p i j : ℕ) : ℤ := ∑ x ∈ S, depthPulse p i x * depthPulse p j (E - x)
def mirroredGram (S : Finset ℤ) (E : ℤ) (p k l : ℕ) : ℤ := ∑ x ∈ S, depthBand p k x * depthBand p l (E - x)
theorem mirroredJointPulse_eq_zero_of_not_dvd (S : Finset ℤ) (E : ℤ) (p i j : ℕ)
    (hnd : ¬ ((p : ℤ) ^ min i j ∣ E)) : mirroredJointPulse S E p i j = 0 := by
  unfold mirroredJointPulse; refine Finset.sum_eq_zero fun x _ => ?_; unfold depthPulse
  match (inferInstance : Decidable ((p : ℤ) ^ i ∣ x)) with
  | Decidable.isFalse hnix => simp only [hnix, ↓reduceIte, zero_mul]
  | Decidable.isTrue hix =>
    match (inferInstance : Decidable ((p : ℤ) ^ j ∣ E - x)) with
    | Decidable.isFalse hnjx => simp only [hnjx, ↓reduceIte, mul_zero]
    | Decidable.isTrue hjx =>
      have h1 : (p : ℤ) ^ min i j ∣ x := dvd_trans (pow_dvd_pow (p : ℤ) (min_le_left i j)) hix
      have h2 : (p : ℤ) ^ min i j ∣ E - x := dvd_trans (pow_dvd_pow (p : ℤ) (min_le_right i j)) hjx
      exact False.elim (hnd (by rw [show E = x + (E - x) by ring]; exact Int.dvd_add h1 h2))
theorem mirroredJointPulse_eq_left_of_le (S : Finset ℤ) (E : ℤ) (p i j : ℕ)
    (hji : j ≤ i) (hdE : (p : ℤ) ^ j ∣ E) : mirroredJointPulse S E p i j = maskedDepthCount S p i := by
  unfold mirroredJointPulse maskedDepthCount; refine Finset.sum_congr rfl fun x _ => ?_; unfold depthPulse
  match (inferInstance : Decidable ((p : ℤ) ^ i ∣ x)) with
  | Decidable.isFalse hnix => simp only [hnix, ↓reduceIte, zero_mul]
  | Decidable.isTrue hix =>
    have hjEx : (p : ℤ) ^ j ∣ E - x := Int.dvd_sub hdE (dvd_trans (pow_dvd_pow (p : ℤ) hji) hix)
    simp only [hjEx, ↓reduceIte, mul_one]
theorem mirroredJointPulse_eq_right_of_lt (S : Finset ℤ) (E : ℤ) (p i j : ℕ)
    (hij : i < j) (hdE : (p : ℤ) ^ i ∣ E) : mirroredJointPulse S E p i j = ∑ x ∈ S, depthPulse p j (E - x) := by
  unfold mirroredJointPulse; refine Finset.sum_congr rfl fun x _ => ?_; unfold depthPulse
  match (inferInstance : Decidable ((p : ℤ) ^ j ∣ E - x)) with
  | Decidable.isFalse hnjx => simp only [hnjx, ↓reduceIte, mul_zero]
  | Decidable.isTrue hjx =>
    have h1 : (p : ℤ) ^ i ∣ E - x := dvd_trans (pow_dvd_pow (p : ℤ) (Nat.le_of_lt hij)) hjx
    have hix : (p : ℤ) ^ i ∣ x := by rw [show x = E - (E - x) by ring]; exact Int.dvd_sub hdE h1
    simp only [hix, ↓reduceIte, one_mul]
theorem mirroredGram_eq_jointPulse_expansion (S : Finset ℤ) (E : ℤ) (p k l : ℕ) :
    mirroredGram S E p k l =
      (p : ℤ) ^ 2 * mirroredJointPulse S E p (k + 1) (l + 1) - (p : ℤ) * mirroredJointPulse S E p (k + 1) l -
      (p : ℤ) * mirroredJointPulse S E p k (l + 1) + mirroredJointPulse S E p k l := by
  unfold mirroredGram mirroredJointPulse depthBand
  calc _ = ∑ x ∈ S, ((p : ℤ) ^ 2 * (depthPulse p (k + 1) x * depthPulse p (l + 1) (E - x)) -
        (p : ℤ) * (depthPulse p (k + 1) x * depthPulse p l (E - x)) -
        (p : ℤ) * (depthPulse p k x * depthPulse p (l + 1) (E - x)) +
        depthPulse p k x * depthPulse p l (E - x)) := Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]

/-! ## Section 2: Minimal Valuation-Lock Anchor `A_lock(H, B)` & K-orial Uniform Lock (`2B ≤ L`) -/
def primorialProd (H : ℕ) : ℕ := ∏ p ∈ (Finset.Icc 1 H).filter Nat.Prime, p
def lcmRange (B : ℕ) : ℕ := (Finset.Icc 1 B).lcm id
def minimalLockAnchor (H B : ℕ) : ℕ := primorialProd H * lcmRange B
theorem lcmRange_eq_lcmAnchorNat (B : ℕ) :
    lcmRange B = lcmAnchorNat B ∧ lcmRange B = lcmAnchorSeq.prod B := by
  obtain ⟨hprod, hfin⟩ := lcm_ef01_prod_eq_lcmAnchorNat_and_finset_lcm B
  exact ⟨hfin.symm, hfin.symm.trans hprod.symm⟩

private theorem primorialProd_pos (H : ℕ) : 1 ≤ primorialProd H := by
  unfold primorialProd; exact Nat.succ_le_of_lt (Finset.prod_pos fun q hq => ((Finset.mem_filter.mp hq).2 : q.Prime).pos)
private theorem lcmRange_pos (B : ℕ) : 1 ≤ lcmRange B := by
  rw [(lcmRange_eq_lcmAnchorNat B).1]; exact lcmAnchorNat_pos B
private theorem minimalLockAnchor_pos (H B : ℕ) : 1 ≤ minimalLockAnchor H B :=
  Nat.mul_pos (primorialProd_pos H) (lcmRange_pos B)
private theorem le_vpNat_of_pow_dvd {p x k : ℕ} (hp : 2 ≤ p) (hx : 1 ≤ x) (hd : p ^ k ∣ x) : k ≤ vpNat p x :=
  (Nat.lt_or_ge (vpNat p x) k).elim
    (fun hlt => False.elim ((vpNat_spec hp hx).2 (dvd_trans (pow_dvd_pow p (Nat.succ_le_of_lt hlt)) hd))) id
private theorem vpNat_mul {p a b : ℕ} (hp : p.Prime) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    vpNat p (a * b) = vpNat p a + vpNat p b := by
  set ea := vpNat p a; set eb := vpNat p b
  have hspec_a : p ^ ea ∣ a ∧ ¬ (p ^ (ea + 1) ∣ a) := vpNat_spec hp.two_le ha
  have hspec_b : p ^ eb ∣ b ∧ ¬ (p ^ (eb + 1) ∣ b) := vpNat_spec hp.two_le hb
  refine (vpNat_eq_iff hp.two_le (Nat.mul_pos ha hb)).mpr
    ⟨by rw [pow_add]; exact Nat.mul_dvd_mul hspec_a.1 hspec_b.1, fun hd => ?_⟩
  obtain ⟨qa, hqa⟩ := hspec_a.1; obtain ⟨qb, hqb⟩ := hspec_b.1
  have hnot_qa : ¬ (p ∣ qa) := fun h => hspec_a.2 (by rw [hqa, pow_succ]; exact mul_dvd_mul_left (p ^ ea) h)
  have hnot_qb : ¬ (p ∣ qb) := fun h => hspec_b.2 (by rw [hqb, pow_succ]; exact mul_dvd_mul_left (p ^ eb) h)
  have hmul : p ^ (ea + eb) * p ∣ p ^ (ea + eb) * (qa * qb) := by
    rw [← pow_succ, show p ^ (ea + eb) * (qa * qb) = a * b by rw [hqa, hqb, pow_add]; ring]; exact hd
  exact (hp.dvd_mul.mp ((mul_dvd_mul_iff_left (Nat.ne_of_gt (pow_pos hp.pos (ea + eb)))).mp hmul)).elim hnot_qa hnot_qb
private theorem prime_pow_dvd_lcm {p k u v : ℕ} (hp : p.Prime) (hu : 1 ≤ u) (hv : 1 ≤ v)
    (hd : p ^ k ∣ Nat.lcm u v) : p ^ k ∣ u ∨ p ^ k ∣ v := by
  rcases Nat.lt_or_ge (vpNat p u) k with h1 | h1
  · rcases Nat.lt_or_ge (vpNat p v) k with h2 | h2
    · exfalso; set m := min (vpNat p u) (vpNat p v)
      have hgu : p ^ m ∣ u := dvd_trans (pow_dvd_pow p (min_le_left _ _)) (vpNat_spec hp.two_le hu).1
      have hgv : p ^ m ∣ v := dvd_trans (pow_dvd_pow p (min_le_right _ _)) (vpNat_spec hp.two_le hv).1
      have hprod : p ^ (m + k) ∣ u * v := by
        rw [pow_add, ← Nat.gcd_mul_lcm u v]; exact Nat.mul_dvd_mul (Nat.dvd_gcd hgu hgv) hd
      have hle : m + k ≤ vpNat p u + vpNat p v := by
        rw [← vpNat_mul hp hu hv]; exact le_vpNat_of_pow_dvd hp.two_le (Nat.mul_pos hu hv) hprod
      have hlt : vpNat p u + vpNat p v < m + k := by
        rcases Nat.lt_or_ge (vpNat p u) (vpNat p v) with huv | huv
        · rw [show m = vpNat p u from min_eq_left huv.le]; linarith
        · rw [show m = vpNat p v from min_eq_right huv]; linarith
      exact Nat.not_le_of_gt hlt hle
    · exact Or.inr (dvd_trans (pow_dvd_pow p h2) (vpNat_spec hp.two_le hv).1)
  · exact Or.inl (dvd_trans (pow_dvd_pow p h1) (vpNat_spec hp.two_le hu).1)
private theorem prime_pow_dvd_lcmAnchorNat_le {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    ∀ m : ℕ, p ^ k ∣ lcmAnchorNat m → p ^ k ≤ m
  | 0, hd => False.elim (hp.not_dvd_one (dvd_trans (dvd_pow_self p (Nat.ne_of_gt hk)) hd))
  | m + 1, hd => (prime_pow_dvd_lcm hp (lcmAnchorNat_pos m) (Nat.succ_pos m) hd).elim
      (fun hl => Nat.le_succ_of_le (prime_pow_dvd_lcmAnchorNat_le hp hk m hl))
      (fun hr => Nat.le_of_dvd (Nat.succ_pos m) hr)
private theorem dvd_of_forall_vpNat_le :
    ∀ a b : ℕ, 1 ≤ a → 1 ≤ b → (∀ p : ℕ, p.Prime → vpNat p a ≤ vpNat p b) → a ∣ b := by
  intro a; induction a using Nat.strong_induction_on with
  | ind a ih =>
    intro b ha hb hvp; rcases eq_or_lt_of_le ha with rfl | ha2
    · exact one_dvd b
    · set p := a.minFac; have hp : p.Prime := Nat.minFac_prime (Nat.ne_of_gt ha2)
      have hpa : p ∣ a := Nat.minFac_dvd a; have ha_mul : p * (a / p) = a := Nat.mul_div_cancel' hpa
      have ha'_pos : 1 ≤ a / p := (Nat.eq_zero_or_pos (a / p)).elim
        (fun h0 => False.elim (Nat.ne_of_gt ha (by rw [← ha_mul, h0, Nat.mul_zero]))) id
      have ha'_lt : a / p < a := lt_of_lt_of_le (show a / p < 2 * (a / p) by linarith)
        (le_trans (Nat.mul_le_mul_right (a / p) hp.two_le) (Nat.le_of_eq ha_mul))
      have hvpb_pos : 1 ≤ vpNat p b :=
        le_trans (le_vpNat_of_pow_dvd hp.two_le ha (by rw [pow_one]; exact hpa)) (hvp p hp)
      have hpb : p ∣ b := by
        have h := dvd_trans (pow_dvd_pow p hvpb_pos) (vpNat_spec hp.two_le hb).1; rwa [pow_one] at h
      have hb_mul : p * (b / p) = b := Nat.mul_div_cancel' hpb
      have hb'_pos : 1 ≤ b / p := (Nat.eq_zero_or_pos (b / p)).elim
        (fun h0 => False.elim (Nat.ne_of_gt hb (by rw [← hb_mul, h0, Nat.mul_zero]))) id
      have hvp' : ∀ q : ℕ, q.Prime → vpNat q (a / p) ≤ vpNat q (b / p) := fun q hq => by
        have hqa := (congrArg (vpNat q) ha_mul.symm).trans (vpNat_mul hq hp.pos ha'_pos)
        have hqb := (congrArg (vpNat q) hb_mul.symm).trans (vpNat_mul hq hp.pos hb'_pos)
        have hle := hvp q hq; rw [hqa, hqb] at hle; exact Nat.le_of_add_le_add_left hle
      rw [← ha_mul, ← hb_mul]; exact mul_dvd_mul_left p (ih (a / p) ha'_lt (b / p) ha'_pos hb'_pos hvp')
private theorem not_dvd_prod_primes {p : ℕ} (hp : p.Prime) :
    ∀ S : Finset ℕ, (∀ q ∈ S, q.Prime ∧ q ≠ p) → ¬ (p ∣ ∏ q ∈ S, q) := by
  intro S; induction S using Finset.induction_on with
  | empty => intro _; rw [Finset.prod_empty]; exact hp.not_dvd_one
  | @insert a s ha ih =>
    intro hS hd; rw [Finset.prod_insert ha] at hd
    exact (hp.dvd_mul.mp hd).elim
      (fun hpa => (hS a (Finset.mem_insert_self a s)).2
        ((Nat.prime_dvd_prime_iff_eq hp (hS a (Finset.mem_insert_self a s)).1).mp hpa).symm)
      (ih fun q hq => hS q (Finset.mem_insert_of_mem hq))
private theorem exists_pos_mul_add_one_dvd {p q : ℕ} (hp : p.Prime) (hnd : ¬ (p ∣ q)) :
    ∃ t : ℕ, 1 ≤ t ∧ p ∣ t * q + 1 := by
  have hcop : Nat.Coprime q p := (hp.coprime_iff_not_dvd.mpr hnd).symm
  have hbez : (1 : ℤ) = (q : ℤ) * Nat.gcdA q p + (p : ℤ) * Nat.gcdB q p := by
    have h := Nat.gcd_eq_gcd_ab q p; rw [hcop.gcd_eq_one, Nat.cast_one] at h; exact h
  have hpZ_ne : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  set a : ℤ := - Nat.gcdA q p; set u : ℤ := a % (p : ℤ); have hu_nn : 0 ≤ u := Int.emod_nonneg a hpZ_ne
  have hdm : (p : ℤ) * (a / (p : ℤ)) + u = a := Int.mul_ediv_add_emod a (p : ℤ)
  set t : ℕ := u.toNat + p
  refine ⟨t, le_trans hp.one_le (Nat.le_add_left p u.toNat), Int.natCast_dvd_natCast.mp ?_⟩
  have htZ : (t : ℤ) = u + (p : ℤ) := by dsimp only [t]; rw [Nat.cast_add, Int.toNat_of_nonneg hu_nn]
  have hu_eq : u = a - (p : ℤ) * (a / (p : ℤ)) := by linarith
  refine ⟨Nat.gcdB q p + (q : ℤ) - (a / (p : ℤ)) * (q : ℤ), ?_⟩
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_one, htZ, hu_eq, hbez]; dsimp only [a]; ring

/-- General translated valuation lock: `v_p(r) < v_p(A)` locks `t*A + r` and positive `t*A - r`. -/
theorem vpNat_translated_add_and_sub {A r p t : ℕ} (hp : p.Prime) (hr : 1 ≤ r)
    (hlt : vpNat p r < vpNat p A) :
    vpNat p (t * A + r) = vpNat p r ∧ (r < t * A → vpNat p (t * A - r) = vpNat p r) := by
  rcases Nat.eq_zero_or_pos A with rfl | hA
  · exact ⟨by rw [Nat.mul_zero, Nat.zero_add], fun h => False.elim (Nat.not_lt_zero r (Nat.mul_zero t ▸ h))⟩
  · set e := vpNat p r; have hspec_r : p ^ e ∣ r ∧ ¬ (p ^ (e + 1) ∣ r) := vpNat_spec hp.two_le hr
    have hd_A : p ^ vpNat p A ∣ A := (vpNat_spec hp.two_le hA).1
    have hAe : p ^ e ∣ t * A := dvd_mul_of_dvd_right (dvd_trans (pow_dvd_pow p (Nat.le_of_lt hlt)) hd_A) t
    have hAe1 : p ^ (e + 1) ∣ t * A := dvd_mul_of_dvd_right (dvd_trans (pow_dvd_pow p (Nat.succ_le_of_lt hlt)) hd_A) t
    refine ⟨(vpNat_eq_iff hp.two_le (le_trans hr (Nat.le_add_left r (t * A)))).mpr
      ⟨Nat.dvd_add hAe hspec_r.1, fun hd => hspec_r.2 ((Nat.dvd_add_right hAe1).mp hd)⟩, fun hrlt => ?_⟩
    refine (vpNat_eq_iff hp.two_le (Nat.sub_pos_of_lt hrlt)).mpr ⟨Nat.dvd_sub hAe hspec_r.1, fun hd => ?_⟩
    have hsum : p ^ (e + 1) ∣ (t * A - r) + r := by rw [Nat.sub_add_cancel hrlt.le]; exact hAe1
    exact hspec_r.2 ((Nat.dvd_add_right hd).mp hsum)
theorem vpNat_lt_minimalLockAnchor {H B p r : ℕ} (hp : p.Prime) (hpH : p ≤ H)
    (hr1 : 1 ≤ r) (hrB : r ≤ B) : vpNat p r < vpNat p (minimalLockAnchor H B) := by
  have hp_dvd : p ∣ primorialProd H :=
    Finset.dvd_prod_of_mem (fun q => q) (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.one_le, hpH⟩, hp⟩)
  have hpe_dvd : p ^ vpNat p r ∣ lcmRange B :=
    dvd_trans (vpNat_spec hp.two_le hr1).1 (Finset.dvd_lcm (f := id) (Finset.mem_Icc.mpr ⟨hr1, hrB⟩))
  have hpow : p ^ (vpNat p r + 1) ∣ minimalLockAnchor H B := by rw [pow_succ']; exact Nat.mul_dvd_mul hp_dvd hpe_dvd
  exact Nat.lt_of_succ_le (le_vpNat_of_pow_dvd hp.two_le (minimalLockAnchor_pos H B) hpow)
theorem minimalLockAnchor_valuation_lock {H B p r t : ℕ} (hp : p.Prime) (hpH : p ≤ H)
    (hr1 : 1 ≤ r) (hrB : r ≤ B) :
    vpNat p (t * minimalLockAnchor H B + r) = vpNat p r ∧
    (r < t * minimalLockAnchor H B → vpNat p (t * minimalLockAnchor H B - r) = vpNat p r) :=
  vpNat_translated_add_and_sub hp hr1 (vpNat_lt_minimalLockAnchor hp hpH hr1 hrB)
/-- Exact divisibility minimality converse for `minimalLockAnchor H B`. -/
theorem minimalLockAnchor_dvd_of_all_translation_lock {H B A' : ℕ}
    (hB : 1 ≤ B) (hBH : B ≤ H) (hA' : 1 ≤ A')
    (hlock : ∀ p : ℕ, p.Prime → p ≤ H → ∀ r : ℕ, 1 ≤ r → r ≤ B → ∀ t : ℕ, 1 ≤ t →
      vpNat p (t * A' + r) = vpNat p r) : minimalLockAnchor H B ∣ A' := by
  refine dvd_of_forall_vpNat_le (minimalLockAnchor H B) A' (minimalLockAnchor_pos H B) hA' fun p hp => ?_
  rw [minimalLockAnchor, vpNat_mul hp (primorialProd_pos H) (lcmRange_pos B)]
  rcases Nat.lt_or_ge H p with hHp | hpH
  · have hndP : ¬ (p ∣ primorialProd H) := by
      unfold primorialProd; exact not_dvd_prod_primes hp _ fun q hq => by
        obtain ⟨hIcc, hqp⟩ := Finset.mem_filter.mp hq
        exact ⟨hqp, Nat.ne_of_lt (lt_of_le_of_lt (Finset.mem_Icc.mp hIcc).2 hHp)⟩
    have hndL : ¬ (p ∣ lcmRange B) := by
      rw [(lcmRange_eq_lcmAnchorNat B).1]; intro hd
      have hle := prime_pow_dvd_lcmAnchorNat_le hp le_rfl B (by rwa [pow_one])
      rw [pow_one] at hle; exact Nat.not_le_of_gt hHp (le_trans hle hBH)
    have hvP : vpNat p (primorialProd H) = 0 := (vpNat_eq_iff hp.two_le (primorialProd_pos H)).mpr
      ⟨by rw [pow_zero]; exact one_dvd _, by rw [Nat.zero_add, pow_one]; exact hndP⟩
    have hvL : vpNat p (lcmRange B) = 0 := (vpNat_eq_iff hp.two_le (lcmRange_pos B)).mpr
      ⟨by rw [pow_zero]; exact one_dvd _, by rw [Nat.zero_add, pow_one]; exact hndL⟩
    rw [hvP, hvL, Nat.zero_add]; exact Nat.zero_le _
  · have hvP_le : vpNat p (primorialProd H) ≤ 1 := by
      set S := (Finset.Icc 1 H).filter Nat.Prime
      have hsplit : p * (∏ q ∈ S.erase p, q) = primorialProd H :=
        Finset.mul_prod_erase S (fun q => q) (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.one_le, hpH⟩, hp⟩)
      have hnd_er : ¬ (p ∣ ∏ q ∈ S.erase p, q) := not_dvd_prod_primes hp (S.erase p) fun q hq => by
        obtain ⟨hne, hqS⟩ := Finset.mem_erase.mp hq; exact ⟨(Finset.mem_filter.mp hqS).2, hne⟩
      have hnd2 : ¬ (p ^ 2 ∣ primorialProd H) := fun hd2 => by
        rw [← hsplit, pow_two] at hd2; exact hnd_er ((mul_dvd_mul_iff_left hp.ne_zero).mp hd2)
      exact (Nat.lt_or_ge 1 (vpNat p (primorialProd H))).elim (fun hlt => False.elim (hnd2
        (dvd_trans (pow_dvd_pow p (Nat.succ_le_of_lt hlt)) (vpNat_spec hp.two_le (primorialProd_pos H)).1))) id
    have hlt_L : vpNat p (lcmRange B) < vpNat p A' := by
      rcases Nat.lt_or_ge (vpNat p (lcmRange B)) (vpNat p A') with hlt | hge
      · exact hlt
      · exfalso; set e := vpNat p A'
        have hpe_le_B : p ^ e ≤ B := (Nat.eq_zero_or_pos e).elim (fun he0 => by rw [he0, pow_zero]; exact hB)
          fun he_pos => prime_pow_dvd_lcmAnchorNat_le hp he_pos B (by
            rw [← (lcmRange_eq_lcmAnchorNat B).1]
            exact dvd_trans (pow_dvd_pow p hge) (vpNat_spec hp.two_le (lcmRange_pos B)).1)
        have hspecA : p ^ e ∣ A' ∧ ¬ (p ^ (e + 1) ∣ A') := vpNat_spec hp.two_le hA'; obtain ⟨⟨q, hq⟩, hndA⟩ := hspecA
        obtain ⟨t, ht1, htq⟩ := exists_pos_mul_add_one_dvd hp
          (fun h => hndA (by rw [hq, pow_succ]; exact mul_dvd_mul_left (p ^ e) h))
        have hr1 : 1 ≤ p ^ e := Nat.one_le_pow e p hp.pos
        have hvp_r : vpNat p (p ^ e) = e := (vpNat_eq_iff hp.two_le hr1).mpr
          ⟨dvd_refl _, Nat.not_dvd_of_pos_of_lt hr1 (Nat.pow_lt_pow_right hp.one_lt (Nat.lt_succ_self e))⟩
        have hEq : vpNat p (t * A' + p ^ e) = e := by rw [hlock p hp hpH (p ^ e) hr1 hpe_le_B t ht1, hvp_r]
        have hd_succ : p ^ (e + 1) ∣ t * A' + p ^ e := by
          rw [hq, pow_succ, show t * (p ^ e * q) + p ^ e = p ^ e * (t * q + 1) by ring]; exact mul_dvd_mul_left (p ^ e) htq
        have hle_succ := le_vpNat_of_pow_dvd hp.two_le (le_trans hr1 (Nat.le_add_left _ _)) hd_succ
        rw [hEq] at hle_succ; exact Nat.not_le_of_gt (Nat.lt_succ_self e) hle_succ
    exact le_trans (Nat.add_le_add_right hvP_le _) (by rw [Nat.add_comm]; exact Nat.succ_le_of_lt hlt_L)

def korialProd (a L : ℕ) : ℕ := ∏ j ∈ Finset.range L, (a + j)
private theorem korialProd_eq_descFactorial {a : ℕ} (ha : 1 ≤ a) (L : ℕ) :
    korialProd a L = (a + L - 1).descFactorial L := by
  induction L with
  | zero => simp [korialProd]
  | succ k ih =>
    unfold korialProd at ih ⊢; rw [Finset.prod_range_succ, ih]; have h1 : 1 ≤ a + k := by linarith
    have hsub : a + (k + 1) - 1 = (a + k - 1) + 1 := by
      rw [show a + (k + 1) - 1 = a + k by rw [← add_assoc, Nat.add_sub_cancel], Nat.sub_add_cancel h1]
    rw [hsub, Nat.succ_descFactorial_succ, Nat.sub_add_cancel h1, mul_comm]
theorem factorial_dvd_korialProd (a L : ℕ) : Nat.factorial L ∣ korialProd a L := by
  cases a with
  | zero =>
    cases L with
    | zero => simp [korialProd]
    | succ k =>
      rw [show korialProd 0 (k + 1) = 0 by
        unfold korialProd; exact Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.succ_pos k)) (by simp)]; exact dvd_zero _
  | succ a' =>
    rw [korialProd_eq_descFactorial (Nat.succ_pos a') L, Nat.descFactorial_eq_factorial_mul_choose]; exact dvd_mul_right _ _
private theorem prod_Icc_eq_factorial : ∀ n : ℕ, ∏ x ∈ Finset.Icc 1 n, x = Nat.factorial n
  | 0 => by simp
  | n + 1 => by
    have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]
      exact ⟨fun ⟨h1, h2⟩ => (eq_or_lt_of_le h2).elim Or.inl (fun hlt => Or.inr ⟨h1, Nat.le_of_lt_succ hlt⟩),
        fun h => h.elim (fun e => ⟨e.symm ▸ Nat.succ_pos n, le_of_eq e⟩) (fun ⟨h1, h2⟩ => ⟨h1, Nat.le_succ_of_le h2⟩)⟩
    have hnot : n + 1 ∉ Finset.Icc 1 n := fun h => Nat.not_le_of_gt (Nat.lt_succ_self n) (Finset.mem_Icc.mp h).2
    rw [hIcc, Finset.prod_insert hnot, prod_Icc_eq_factorial n, Nat.factorial_succ]
/-- Uniform K-orial valuation lock for `2 * B ≤ L`, `1 ≤ a`, `p ≤ L`, and `1 ≤ r ≤ B`. -/
theorem korialProd_uniform_valuation_lock {a L B p r t : ℕ} (ha : 1 ≤ a) (hL : 2 * B ≤ L)
    (hp : p.Prime) (hpL : p ≤ L) (hr1 : 1 ≤ r) (hrB : r ≤ B) :
    vpNat p r < vpNat p (Nat.factorial L) ∧ vpNat p (Nat.factorial L) ≤ vpNat p (korialProd a L) ∧
    vpNat p (t * korialProd a L + r) = vpNat p r ∧ (r < t * korialProd a L → vpNat p (t * korialProd a L - r) = vpNat p r) := by
  have hlt_fac : vpNat p r < vpNat p (Nat.factorial L) := by
    set e := vpNat p r; rcases Nat.eq_zero_or_pos e with he0 | he_pos
    · rw [he0]; exact le_vpNat_of_pow_dvd hp.two_le (Nat.factorial_pos L) (by rw [pow_one]; exact Nat.dvd_factorial hp.pos hpL)
    · set u := p ^ e; have hu_dvd : u ∣ r := (vpNat_spec hp.two_le hr1).1
      have hu1 : 1 ≤ u := Nat.one_le_pow e p hp.pos; have huB : u ≤ B := le_trans (Nat.le_of_dvd hr1 hu_dvd) hrB
      have huv : u ≠ 2 * u := fun h => by linarith
      have hsub : ({u, 2 * u} : Finset ℕ) ⊆ Finset.Icc 1 L := fun x hx => by
        rcases Finset.mem_insert.mp hx with rfl | hx2
        · exact Finset.mem_Icc.mpr ⟨hu1, by linarith⟩
        · rw [Finset.mem_singleton.mp hx2]; exact Finset.mem_Icc.mpr ⟨by linarith, by linarith⟩
      have hprod_uv : ∏ x ∈ ({u, 2 * u} : Finset ℕ), x = u * (2 * u) := by
        rw [Finset.prod_insert (fun h => huv (Finset.mem_singleton.mp h)), Finset.prod_singleton]
      have hd_uv : u * (2 * u) ∣ Nat.factorial L := by
        rw [← hprod_uv, ← prod_Icc_eq_factorial L]
        exact Finset.prod_dvd_prod_of_subset ({u, 2 * u} : Finset ℕ) (Finset.Icc 1 L) (fun x => x) hsub
      have hd_pe1 : p ^ (e + 1) ∣ Nat.factorial L := dvd_trans (pow_dvd_pow p (Nat.add_le_add_left he_pos e))
        (dvd_trans ⟨2, by dsimp only [u]; rw [pow_add]; ring⟩ hd_uv)
      exact Nat.lt_of_succ_le (le_vpNat_of_pow_dvd hp.two_le (Nat.factorial_pos L) hd_pe1)
  have hkor_pos : 1 ≤ korialProd a L := by
    unfold korialProd; exact Finset.prod_pos fun j _ => lt_of_lt_of_le ha (Nat.le_add_right a j)
  have hfac_le_kor : vpNat p (Nat.factorial L) ≤ vpNat p (korialProd a L) :=
    le_vpNat_of_pow_dvd hp.two_le hkor_pos (dvd_trans (vpNat_spec hp.two_le (Nat.factorial_pos L)).1 (factorial_dvd_korialProd a L))
  obtain ⟨hadd, hsub⟩ := vpNat_translated_add_and_sub hp hr1 (lt_of_lt_of_le hlt_fac hfac_le_kor)
  exact ⟨hlt_fac, hfac_le_kor, hadd, hsub⟩
theorem valuation_lock_negative_control_120 :
    vpNat 5 125 = 3 ∧ vpNat 5 5 = 1 ∧ vpNat 5 (1 * 120 + 5) ≠ vpNat 5 5 := by
  have h125 : vpNat 5 125 = 3 := (vpNat_eq_iff (by norm_num) (by norm_num)).mpr
    ⟨⟨1, by norm_num⟩, Nat.not_dvd_of_pos_of_lt (by norm_num) (by norm_num)⟩
  have h5 : vpNat 5 5 = 1 := (vpNat_eq_iff (by norm_num) (by norm_num)).mpr
    ⟨⟨1, by norm_num⟩, Nat.not_dvd_of_pos_of_lt (by norm_num) (by norm_num)⟩
  refine ⟨h125, h5, ?_⟩; rw [show 1 * 120 + 5 = 125 by norm_num, h125, h5]; norm_num

/-! ## Section 3: Recursive Prefix Sufficiency & Pure-`ℚ` Discrete Rational Telescoping Tail -/
theorem recursive_prefix_minFac_lt {A x : ℕ} (hx2 : 2 ≤ x) (hsq : x < A * A) (hnp : ¬ x.Prime) : x.minFac < A := by
  have hmf_sq : x.minFac * x.minFac ≤ x := by
    have h := Nat.minFac_sq_le_self (lt_of_lt_of_le (Nat.succ_pos 1) hx2) hnp; rwa [pow_two] at h
  exact (Nat.lt_or_ge x.minFac A).elim id
    (fun hge => False.elim (Nat.not_le_of_gt hsq (le_trans (Nat.mul_le_mul hge hge) hmf_sq)))
theorem strip_below_anchor_leaves_one_or_prime {A x m : ℕ} (hm1 : 1 ≤ m) (hmx : m ≤ x)
    (hsq : x < A * A) (hrough : ∀ p : ℕ, p.Prime → p ∣ m → A ≤ p) : m = 1 ∨ m.Prime := by
  rcases eq_or_lt_of_le hm1 with rfl | hm2
  · exact Or.inl rfl
  · match Nat.decidablePrime m with
    | Decidable.isTrue hpr => exact Or.inr hpr
    | Decidable.isFalse hnp =>
      have hmf_ge : A ≤ m.minFac := hrough m.minFac (Nat.minFac_prime (Nat.ne_of_gt hm2)) (Nat.minFac_dvd m)
      exact False.elim (Nat.not_le_of_gt (recursive_prefix_minFac_lt (Nat.succ_le_of_lt hm2) (lt_of_le_of_lt hmx hsq) hnp) hmf_ge)
theorem multi_primorial_self_contained_horizon {P_prod W_n : ℕ} (h : P_prod ≤ W_n) :
    W_n * P_prod ≤ W_n * W_n := Nat.mul_le_mul_left W_n h

private theorem rational_telescoping_poly {a : ℚ} (ha : 0 ≤ a) :
    ∀ m : ℕ, (m : ℚ) * a ^ m ≤ (a + 1) * ((a + 1) ^ m - a ^ m)
  | 0 => by simp
  | m + 1 => by
    have ih := rational_telescoping_poly ha m
    have hstep : (a + 1) ^ (m + 1) - a ^ (m + 1) = (a + 1) * ((a + 1) ^ m - a ^ m) + a ^ m := by rw [pow_succ, pow_succ]; ring
    have h2 : (a + 1) * ((m : ℚ) * a ^ m + a ^ m) ≤ (a + 1) * ((a + 1) * ((a + 1) ^ m - a ^ m) + a ^ m) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have ham_nn : 0 ≤ ((m : ℚ) + 1) * a ^ m := mul_nonneg (add_nonneg (Nat.cast_nonneg m) zero_le_one) (pow_nonneg ha m)
    have h3 : ((m + 1 : ℕ) : ℚ) * a ^ (m + 1) ≤ (a + 1) * ((m : ℚ) * a ^ m + a ^ m) := by
      rw [Nat.cast_add, Nat.cast_one, pow_succ]
      have hdiff : (a + 1) * ((m : ℚ) * a ^ m + a ^ m) - ((m : ℚ) + 1) * (a ^ m * a) = ((m : ℚ) + 1) * a ^ m := by ring
      linarith
    rw [hstep]; exact le_trans h3 h2
/-- Elementary pure-`ℚ` rational telescoping step (`k ≥ 2`, `n ≥ 2`). -/
theorem rational_telescoping_step {k n : ℕ} (hk : 2 ≤ k) (hn : 2 ≤ n) :
    ((k : ℚ) - 1) / (n : ℚ) ^ k ≤ 1 / ((n : ℚ) - 1) ^ (k - 1) - 1 / (n : ℚ) ^ (k - 1) := by
  set m := k - 1; have hm_add : m + 1 = k := Nat.sub_add_cancel (le_trans (by norm_num : 1 ≤ 2) hk)
  have hk_cast : (k : ℚ) - 1 = (m : ℚ) := by rw [← hm_add, Nat.cast_add, Nat.cast_one]; ring
  set a : ℚ := (n : ℚ) - 1; have hnQ : (2 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
  have ha_pos : (0 : ℚ) < a := by dsimp only [a]; linarith
  have hb_eq : (n : ℚ) = a + 1 := by dsimp only [a]; ring
  have hb_pos : (0 : ℚ) < a + 1 := by linarith
  set D : ℚ := a ^ m * (a + 1) ^ (m + 1); have hD_pos : 0 < D := mul_pos (pow_pos ha_pos m) (pow_pos hb_pos (m + 1))
  rw [hk_cast, ← hm_add, hb_eq]; refine le_of_mul_le_mul_right ?_ hD_pos
  have hL : ((m : ℚ) / (a + 1) ^ (m + 1)) * D = (m : ℚ) * a ^ m := by
    dsimp only [D]; rw [mul_comm (a ^ m), ← mul_assoc, div_mul_cancel₀ _ (ne_of_gt (pow_pos hb_pos (m + 1)))]
  have hR1 : (1 / a ^ m) * (a ^ m * (a + 1) ^ (m + 1)) = (a + 1) ^ (m + 1) := by
    rw [← mul_assoc, div_mul_cancel₀ _ (ne_of_gt (pow_pos ha_pos m)), one_mul]
  have hR2 : (1 / (a + 1) ^ m) * (a ^ m * (a + 1) ^ (m + 1)) = a ^ m * (a + 1) := by
    have hfac : a ^ m * (a + 1) ^ (m + 1) = (a + 1) ^ m * (a ^ m * (a + 1)) := by rw [pow_succ]; ring
    rw [hfac, ← mul_assoc, div_mul_cancel₀ _ (ne_of_gt (pow_pos hb_pos m)), one_mul]
  have hR : (1 / a ^ m - 1 / (a + 1) ^ m) * D = (a + 1) * ((a + 1) ^ m - a ^ m) := by
    dsimp only [D]; rw [sub_mul, hR1, hR2, pow_succ]; ring
  rw [hL, hR]; exact rational_telescoping_poly (le_of_lt ha_pos) m
private theorem ioc_eq_empty_of_le {z b : ℕ} (h : b ≤ z) : Finset.Ioc z b = ∅ := by
  ext n; simp only [Finset.mem_Ioc, Finset.notMem_empty, iff_false]
  exact fun ⟨h1, h2⟩ => Nat.not_le_of_gt h1 (le_trans h2 h)
private theorem rational_telescoping_Ioc_sum {k z : ℕ} (hk : 2 ≤ k) (hz : 1 ≤ z) :
    ∀ M : ℕ, ∑ n ∈ Finset.Ioc z M, ((k : ℚ) - 1) / (n : ℚ) ^ k ≤
      1 / (z : ℚ) ^ (k - 1) - 1 / ((max z M : ℕ) : ℚ) ^ (k - 1)
  | 0 => le_of_eq (by rw [ioc_eq_empty_of_le (Nat.zero_le z), Finset.sum_empty, max_eq_left (Nat.zero_le z), sub_self])
  | M + 1 => by
    rcases Nat.lt_or_ge M z with hlt | hge
    · exact le_of_eq (by rw [ioc_eq_empty_of_le (Nat.succ_le_of_lt hlt), Finset.sum_empty, max_eq_left (Nat.succ_le_of_lt hlt), sub_self])
    · have hIoc : Finset.Ioc z (M + 1) = insert (M + 1) (Finset.Ioc z M) := by
        ext n; simp only [Finset.mem_Ioc, Finset.mem_insert]
        exact ⟨fun ⟨h1, h2⟩ => (eq_or_lt_of_le h2).elim Or.inl (fun hlt' => Or.inr ⟨h1, Nat.le_of_lt_succ hlt'⟩),
          fun h => h.elim (fun e => ⟨e.symm ▸ Nat.lt_succ_of_le hge, le_of_eq e⟩) (fun ⟨h1, h2⟩ => ⟨h1, Nat.le_succ_of_le h2⟩)⟩
      have hnot : M + 1 ∉ Finset.Ioc z M := fun h => Nat.not_le_of_gt (Nat.lt_succ_self M) (Finset.mem_Ioc.mp h).2
      have ih := rational_telescoping_Ioc_sum hk hz M; rw [max_eq_right hge] at ih
      have hstep := rational_telescoping_step hk (Nat.succ_le_succ (le_trans hz hge))
      have hsub1 : ((M + 1 : ℕ) : ℚ) - 1 = (M : ℚ) := by rw [Nat.cast_add, Nat.cast_one]; ring
      rw [hsub1] at hstep; rw [hIoc, Finset.sum_insert hnot, max_eq_right (Nat.le_succ_of_le hge)]; linarith
/-- Pure-`ℚ` discrete rational telescoping finite-tail bound (`k ≥ 2`, `z ≥ 1`, `U ≥ 0`). -/
theorem rational_telescoping_finite_tail {k z M : ℕ} (hk : 2 ≤ k) (hz : 1 ≤ z) (U : ℚ) (hU : 0 ≤ U) :
    ∑ n ∈ Finset.Ioc z M, U / (n : ℚ) ^ k ≤ U / (((k : ℚ) - 1) * (z : ℚ) ^ (k - 1)) := by
  have hkm1_pos : (0 : ℚ) < (k : ℚ) - 1 := by
    have hkQ : (2 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk
    linarith
  have htail_nn : (0 : ℚ) ≤ 1 / ((max z M : ℕ) : ℚ) ^ (k - 1) := div_nonneg zero_le_one (pow_nonneg (Nat.cast_nonneg _) _)
  have hsum1 : ∑ n ∈ Finset.Ioc z M, ((k : ℚ) - 1) / (n : ℚ) ^ k ≤ 1 / (z : ℚ) ^ (k - 1) := by
    linarith [rational_telescoping_Ioc_sum hk hz M]
  have hfac : ∀ c : ℚ, ∑ n ∈ Finset.Ioc z M, c / (n : ℚ) ^ k = c * ∑ n ∈ Finset.Ioc z M, (1 : ℚ) / (n : ℚ) ^ k :=
    fun c => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => (mul_one_div c _).symm
  rw [hfac U]; refine le_of_mul_le_mul_right ?_ hkm1_pos
  have hR : (U / (((k : ℚ) - 1) * (z : ℚ) ^ (k - 1))) * ((k : ℚ) - 1) = U / (z : ℚ) ^ (k - 1) := by
    rw [mul_comm ((k : ℚ) - 1) ((z : ℚ) ^ (k - 1)), div_mul_eq_div_div, div_mul_cancel₀ _ (ne_of_gt hkm1_pos)]
  rw [hR, show (U * ∑ n ∈ Finset.Ioc z M, (1 : ℚ) / (n : ℚ) ^ k) * ((k : ℚ) - 1) =
    U * (((k : ℚ) - 1) * ∑ n ∈ Finset.Ioc z M, (1 : ℚ) / (n : ℚ) ^ k) by ring,
    ← hfac ((k : ℚ) - 1), ← mul_one_div U ((z : ℚ) ^ (k - 1))]
  exact mul_le_mul_of_nonneg_left hsum1 hU

end
end ExactFlickerTheorem.LimitsAndBounds.PrimeGaps.MinimalAnchorValuationLockAndMirroredGramBridge
