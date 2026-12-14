module
public import RiemannHypothesis.Research.ImaginaryCoordinateGridAndWaveShearBridge
public import PrimePulseGenerator.PrimePulseGeneratorSource
public import PrimePulseGenerator.PrimeWavePulseGeneratorSource
public import PrimePulseGenerator.FactorialPrimorialGeneratorSource
public import PrimePulseGenerator.FTDMPrimeSourceGenerator
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.NumberTheory.Wilson
public import Mathlib.Data.Finsupp.Basic
set_option autoImplicit false
namespace ExactFlickerTheorem.RiemannHypothesis.Research.ImaginaryPrimePulseGeneratorBridge
@[expose] public section
open ExactFlickerTheorem.Topologies.Domains.NaturalNumbers ExactFlickerTheorem.Topologies.Domains.SignedIntegerDomains
open ExactFlickerTheorem.RiemannHypothesis.Research.ImaginaryModularSignatureAndSpeciesBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.GaussianSpeciesRSCAndHNFBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.ImaginaryCoordinateGridAndWaveShearBridge
open ExactFlickerTheorem.PrimePulseGenerator.PrimePulseGeneratorSource ExactFlickerTheorem.PrimePulseGenerator.FactorialPrimorialGeneratorSource
-- SECTION 1: DUAL-CHANNEL ZERO-`mod`/`gcd`/`abs` DIVISIBILITY PULSE
def bPulseℤ (v m : ℤ) : ℤ := (m / v) - ((m - 1) / v)
private lemma bPulseℤ_zero_of_not_dvd {v m : ℤ} (hv : 0 < v) (hd : ¬ (v ∣ m)) : bPulseℤ v m = 0 := by
  have hv_ne : v ≠ 0 := Int.ne_of_gt hv; have hdm := Int.mul_ediv_add_emod m v; have hr0 := Int.emod_nonneg m hv_ne; have hrv := Int.emod_lt_of_pos m hv
  have hr1 : 1 ≤ m % v := Int.add_one_le_of_lt ((Int.lt_or_eq_of_le hr0).resolve_right (fun h0 => hd (Int.dvd_of_emod_eq_zero h0.symm)))
  have hr1_nn : 0 ≤ m % v - 1 := by
    have h := Int.add_le_add_right hr1 (-1)
    rwa [show (1 : ℤ) + -1 = 0 by rfl, show m % v + -1 = m % v - 1 by ring] at h
  have hr1_lt : m % v - 1 < v :=
    Int.lt_trans (Int.lt_iff_add_one_le.mpr (by rw [show m % v - 1 + 1 = m % v by ring])) hrv
  have hrem : (m % v - 1) / v = 0 := Int.ediv_eq_zero_of_lt hr1_nn hr1_lt
  unfold bPulseℤ
  rw [show m - 1 = (m % v - 1) + (m / v) * v by (conv_lhs => rw [← hdm]); ring, Int.add_mul_ediv_right _ _ hv_ne, hrem, Int.zero_add, Int.sub_self]
theorem bPulseℤ_eq_one_iff_dvd {v m : ℤ} (hv : 0 < v) : bPulseℤ v m = 1 ↔ v ∣ m := by
  have hv_ne : v ≠ 0 := Int.ne_of_gt hv; by_cases hd : v ∣ m
  · rcases hd with ⟨k, rfl⟩; unfold bPulseℤ
    have hv1_nn : 0 ≤ v - 1 := by
      have h := Int.add_le_add_right (Int.add_one_le_of_lt hv) (-1)
      rwa [show (0 : ℤ) + 1 + -1 = 0 by rfl, show v + -1 = v - 1 by ring] at h
    have hv1_lt : v - 1 < v := Int.lt_iff_add_one_le.mpr (by rw [show v - 1 + 1 = v by ring])
    have hrem : ((v - 1) + (k - 1) * v) / v = k - 1 := by
      rw [Int.add_mul_ediv_right _ _ hv_ne, Int.ediv_eq_zero_of_lt hv1_nn hv1_lt, Int.zero_add]
    rw [show (v * k) / v = k by rw [Int.mul_comm, Int.mul_ediv_cancel _ hv_ne], show v * k - 1 = (v - 1) + (k - 1) * v by ring, hrem]
    exact ⟨fun _ => ⟨k, rfl⟩, fun _ => by ring⟩
  · rw [bPulseℤ_zero_of_not_dvd hv hd]; exact ⟨(fun h => by cases h), fun h => absurd h hd⟩
theorem bPulseℤ_eq_zero_or_one {v m : ℤ} (hv : 0 < v) : bPulseℤ v m = 0 ∨ bPulseℤ v m = 1 :=
  if hd : v ∣ m then Or.inr ((bPulseℤ_eq_one_iff_dvd hv).mpr hd) else Or.inl (bPulseℤ_zero_of_not_dvd hv hd)
theorem bPulseℤ_eq_zero_iff_not_dvd {v m : ℤ} (hv : 0 < v) : bPulseℤ v m = 0 ↔ ¬ (v ∣ m) := by
  rw [← bPulseℤ_eq_one_iff_dvd hv]; rcases bPulseℤ_eq_zero_or_one hv (m := m) with h | h <;> rw [h]
  · exact ⟨(fun _ h1 => by cases h1), fun _ => rfl⟩
  · exact ⟨(fun h1 => by cases h1), fun h1 => absurd rfl h1⟩
private lemma bPulseℤ_mul_eq_one_iff {n a b : ℤ} (hn : 0 < n) : bPulseℤ n a * bPulseℤ n b = 1 ↔ n ∣ a ∧ n ∣ b := by
  rw [← bPulseℤ_eq_one_iff_dvd hn, ← bPulseℤ_eq_one_iff_dvd hn]
  rcases bPulseℤ_eq_zero_or_one hn (m := a) with ha | ha <;> rcases bPulseℤ_eq_zero_or_one hn (m := b) with hb | hb <;> rw [ha, hb]
  · exact ⟨(fun h => by cases h), fun h => by cases h.1⟩
  · exact ⟨(fun h => by cases h), fun h => by cases h.1⟩
  · exact ⟨(fun h => by cases h), fun h => by cases h.2⟩
  · exact ⟨fun _ => ⟨rfl, rfl⟩, fun _ => rfl⟩
def bPulseGauss (π α : GaussInt) : ℤ := let n := gaussNormSq π; let p := α * gaussConj π; bPulseℤ n p.re * bPulseℤ n p.im
private lemma gauss_mul_conj_eq (π : GaussInt) : π * gaussConj π = ⟨gaussNormSq π, 0⟩ := by ext <;> [ (simp [gaussConj, gaussNormSq]); (simp [gaussConj]; ring) ]
theorem bPulseGauss_eq_one_iff_dvd {π α : GaussInt} (hπ : π ≠ 0) : bPulseGauss π α = 1 ↔ π ∣ α := by
  unfold bPulseGauss; rw [bPulseℤ_mul_eq_one_iff ((gaussNormSq_pos_iff π).mpr hπ)]; constructor
  · rintro ⟨⟨u, hu⟩, ⟨v, hv⟩⟩
    have hc_ne : gaussConj π ≠ 0 := fun hc => hπ (by have := congrArg gaussConj hc; rw [gaussConj_involutive] at this; exact this.trans (by ext <;> simp [gaussConj]))
    have hsub : α * gaussConj π = (π * ⟨u, v⟩) * gaussConj π := by rw [mul_assoc, mul_comm ⟨u, v⟩ (gaussConj π), ← mul_assoc, gauss_mul_conj_eq]; ext <;> simp [hu, hv]
    have hns : gaussNormSq (α - π * ⟨u, v⟩) * gaussNormSq (gaussConj π) = 0 := by
      rw [← gaussNormSq_mul, sub_mul, hsub, sub_self, (gaussNormSq_eq_zero_iff 0).mpr rfl]
    have hdiff0 := (gaussNormSq_eq_zero_iff _).mp ((Int.mul_eq_zero.mp hns).resolve_right (Int.ne_of_gt ((gaussNormSq_pos_iff _).mpr hc_ne)))
    exact ⟨⟨u, v⟩, by ext <;> [exact Int.sub_eq_zero.mp (congrArg GaussInt.re hdiff0); exact Int.sub_eq_zero.mp (congrArg GaussInt.im hdiff0)]⟩
  · rintro ⟨q, rfl⟩; rw [show π * q * gaussConj π = q * ⟨gaussNormSq π, 0⟩ by rw [mul_comm π q, mul_assoc, gauss_mul_conj_eq]]; exact ⟨⟨q.re, by simp; ring⟩, ⟨q.im, by simp; ring⟩⟩
instance instDecidableDvdGaussInt : DecidableRel (α := GaussInt) (· ∣ ·) := fun π α =>
  if hπ : π = 0 then
    decidable_of_iff (α = 0) (by rw [hπ]; exact (zero_dvd_iff (a := α)).symm)
  else
    decidable_of_iff (bPulseGauss π α = 1) (bPulseGauss_eq_one_iff_dvd hπ)
instance instDecidableGaussInPrimaryQ1 : DecidablePred gaussInPrimaryQ1 := fun z =>
  decidable_of_iff (0 < z.re ∧ 0 ≤ z.im) Iff.rfl
theorem bPulseGauss_eq_zero_or_one {π α : GaussInt} (hπ : π ≠ 0) : bPulseGauss π α = 0 ∨ bPulseGauss π α = 1 := by
  have hn := (gaussNormSq_pos_iff π).mpr hπ
  rcases bPulseℤ_eq_zero_or_one hn (m := (α * gaussConj π).re) with ha | ha <;> rcases bPulseℤ_eq_zero_or_one hn (m := (α * gaussConj π).im) with hb | hb <;>
    [left; left; left; right] <;> (unfold bPulseGauss; dsimp only; rw [ha, hb]; rfl)
theorem bPulseGauss_eq_zero_iff_not_dvd {π α : GaussInt} (hπ : π ≠ 0) : bPulseGauss π α = 0 ↔ ¬ (π ∣ α) := by
  rw [← bPulseGauss_eq_one_iff_dvd hπ]; rcases bPulseGauss_eq_zero_or_one hπ (α := α) with h | h <;> rw [h]
  · exact ⟨(fun _ h1 => by cases h1), fun _ => rfl⟩
  · exact ⟨(fun h1 => by cases h1), fun h1 => absurd rfl h1⟩
def bPulseEisen (π α : EisenInt) : ℤ := let n := eisenNormSq π; let p := α * eisenConj π; bPulseℤ n p.re * bPulseℤ n p.om
private lemma eisen_mul_conj_eq (π : EisenInt) : π * eisenConj π = ⟨eisenNormSq π, 0⟩ := by ext <;> [ (simp [eisenConj, eisenNormSq]; ring); (simp [eisenConj]; ring) ]
theorem bPulseEisen_eq_one_iff_dvd {π α : EisenInt} (hπ : π ≠ 0) : bPulseEisen π α = 1 ↔ π ∣ α := by
  unfold bPulseEisen; rw [bPulseℤ_mul_eq_one_iff ((eisenNormSq_pos_iff π).mpr hπ)]; constructor
  · rintro ⟨⟨u, hu⟩, ⟨v, hv⟩⟩
    have hc_ne : eisenConj π ≠ 0 := fun hc => hπ (by
      have hre := congrArg EisenInt.re hc; have hom := congrArg EisenInt.om hc
      simp only [eisenConj, eisen_zero_re, eisen_zero_om] at hre hom
      have hom0 : π.om = 0 := Int.neg_eq_zero.mp hom
      rw [hom0, Int.sub_zero] at hre
      ext <;> simp only [eisen_zero_re, eisen_zero_om] <;> assumption)
    have hsub : α * eisenConj π = (π * ⟨u, v⟩) * eisenConj π := by rw [mul_assoc, mul_comm ⟨u, v⟩ (eisenConj π), ← mul_assoc, eisen_mul_conj_eq]; ext <;> simp [hu, hv]
    have hns : eisenNormSq (α - π * ⟨u, v⟩) * eisenNormSq (eisenConj π) = 0 := by rw [← eisenNormSq_mul, sub_mul, hsub, sub_self, (eisenNormSq_eq_zero_iff 0).mpr rfl]
    exact ⟨⟨u, v⟩, sub_eq_zero.mp ((eisenNormSq_eq_zero_iff _).mp ((Int.mul_eq_zero.mp hns).resolve_right (Int.ne_of_gt ((eisenNormSq_pos_iff _).mpr hc_ne))))⟩
  · rintro ⟨q, rfl⟩; rw [show π * q * eisenConj π = q * ⟨eisenNormSq π, 0⟩ by rw [mul_comm π q, mul_assoc, eisen_mul_conj_eq]]; exact ⟨⟨q.re, by simp; ring⟩, ⟨q.om, by simp; ring⟩⟩
instance instDecidableDvdEisenInt : DecidableRel (α := EisenInt) (· ∣ ·) := fun π α =>
  if hπ : π = 0 then
    decidable_of_iff (α = 0) (by rw [hπ]; exact (zero_dvd_iff (a := α)).symm)
  else
    decidable_of_iff (bPulseEisen π α = 1) (bPulseEisen_eq_one_iff_dvd hπ)
private lemma gauss_bezout_aux : ∀ (n : ℕ) (x y : GaussInt), (gaussNormSq y).toNat = n → ∃ g u v : GaussInt, g ∣ x ∧ g ∣ y ∧ g = u * x + v * y := by
  intro n; induction n using Nat.strong_induction_on with | ind n ih =>
    intro x y hn; by_cases hy : y = 0; · subst hy; exact ⟨x, 1, 0, dvd_refl x, dvd_zero x, by ring⟩
    set sig := gaussQRSignature x y; have hrec := gaussQRSignature_reconstruct hy (α := x); have hbd := gaussQRSignature_normSq_bound x y
    have hy_pos := (gaussNormSq_pos_iff y).mpr hy; have hr_nn := gaussNormSq_nonneg sig.remainder
    have hlt : (gaussNormSq sig.remainder).toNat < n := by
      rw [← hn, ← Int.ofNat_lt, Int.toNat_of_nonneg hr_nn, Int.toNat_of_nonneg (Int.le_of_lt hy_pos)]
      rcases Int.lt_or_eq_of_le hr_nn with hr_pos | hr0
      · have h2r : gaussNormSq sig.remainder + 1 ≤ 2 * gaussNormSq sig.remainder := by
          have h := Int.add_le_add_left (Int.add_one_le_of_lt hr_pos) (gaussNormSq sig.remainder)
          rwa [show (0 : ℤ) + 1 = 1 by rfl, show gaussNormSq sig.remainder + gaussNormSq sig.remainder = 2 * gaussNormSq sig.remainder by ring] at h
        exact Int.lt_iff_add_one_le.mpr (Int.le_trans h2r hbd)
      · rw [← hr0]; exact hy_pos
    obtain ⟨g, u', v', hgy, hgr, hlin⟩ := ih _ hlt y sig.remainder rfl
    exact ⟨g, v', u' - v' * sig.quotient, hrec ▸ dvd_add (dvd_mul_of_dvd_right hgy _) hgr, hgy, by rw [hlin, ← hrec]; ring⟩
private lemma gauss_bezout_coprime_of_not_dvd {π W : GaussInt} (hπ : isGaussPrimaryPrime π) (hnd : ¬ (π ∣ W)) : ∃ u v : GaussInt, u * π + v * W = 1 := by
  obtain ⟨g, u, v, hgπ, hgW, hlin⟩ := gauss_bezout_aux (gaussNormSq W).toNat π W rfl
  have hπ_pos : 0 < gaussNormSq π := Int.lt_of_lt_of_le (Int.ofNat_lt.mpr (Nat.succ_pos 1)) hπ.2.1
  have hg_ne : g ≠ 0 := fun h0 => (gaussNormSq_pos_iff π).mp hπ_pos (by rw [h0, zero_dvd_iff] at hgπ; exact hgπ)
  have hdec := gaussPrimaryDecompose hg_ne; set g₁ := gaussPrimaryPart g; have hg₁_g : g₁ ∣ g := ⟨gaussPrimaryUnit g, by rw [mul_comm]; exact hdec.2.2.symm⟩
  have hg₁_ns : gaussNormSq g₁ = gaussNormSq g := by have := congrArg gaussNormSq hdec.2.2; rw [gaussNormSq_mul, hdec.1, one_mul] at this; exact this
  have hg1 : gaussNormSq g = 1 := by
    rcases Int.lt_or_eq_of_le ((gaussNormSq_pos_iff g).mpr hg_ne) with hg2lt | hg1eq
    · have hg2 : 2 ≤ gaussNormSq g₁ := by
        rw [hg₁_ns]; have h := Int.add_one_le_of_lt hg2lt; rwa [show (0 : ℤ) + 1 + 1 = 2 by rfl] at h
      exact False.elim (hnd (dvd_trans ((hπ.2.2 g₁ hdec.2.1 hg2 (dvd_trans hg₁_g hgπ)) ▸ hg₁_g) hgW))
    · exact hg1eq.symm
  exact ⟨u * gaussConj g, v * gaussConj g, by rw [show (u * gaussConj g) * π + (v * gaussConj g) * W = (u * π + v * W) * gaussConj g by ring, ← hlin, gauss_mul_conj_eq, hg1]; ext <;> rfl⟩
theorem gaussPrimaryPrime_dvd_mul {π a b : GaussInt} (hπ : isGaussPrimaryPrime π) (hdvd : π ∣ a * b) : π ∣ a ∨ π ∣ b := by
  by_cases ha : π ∣ a; · exact Or.inl ha
  right; obtain ⟨u, v, huv⟩ := gauss_bezout_coprime_of_not_dvd hπ ha; rcases hdvd with ⟨k, hk⟩
  exact ⟨u * b + v * k, by rw [mul_add, ← mul_assoc, ← mul_assoc, show π * u * b = b * (u * π) by ring, show π * v * k = v * (π * k) by ring, ← hk, show b * (u * π) + v * (a * b) = b * (u * π + v * a) by ring, huv, mul_one]⟩
-- SECTION 2: 5-WAY `LAW-1` SINGLE-CARRIER LOCK (`S1 = S2 = S3 = S4 = S5`)
private lemma int_le_one_cases {x : ℤ} (h1 : -1 ≤ x) (h2 : x ≤ 1) : x = -1 ∨ x = 0 ∨ x = 1 := by
  rcases Int.lt_or_eq_of_le h1 with hgt | heq
  · rcases Int.lt_or_eq_of_le h2 with hlt | heq2
    · have h0a : 0 ≤ x := by have h := Int.add_one_le_of_lt hgt; rwa [show (-1 : ℤ) + 1 = 0 by rfl] at h
      have h0b : x ≤ 0 := by have h := Int.add_le_add_right (Int.add_one_le_of_lt hlt) (-1); rwa [show x + 1 + -1 = x by ring, show (1 : ℤ) + -1 = 0 by rfl] at h
      exact Or.inr (Or.inl (Int.le_antisymm h0b h0a))
    · exact Or.inr (Or.inr heq2)
  · exact Or.inl heq.symm

theorem gaussNormSq_eq_one_iff (u : GaussInt) : gaussNormSq u = 1 ↔ u = 1 ∨ u = -1 ∨ u = gaussI ∨ u = -gaussI := by
  have hsq_nn : ∀ x : ℤ, 0 ≤ x * x := fun x => by
    rcases Int.le_total x 0 with hx | hx
    · exact Int.neg_mul_neg x x ▸ Int.mul_nonneg (Int.neg_nonneg_of_nonpos hx) (Int.neg_nonneg_of_nonpos hx)
    · exact Int.mul_nonneg hx hx
  have hle1_of_sq : ∀ x : ℤ, x * x ≤ 1 → -1 ≤ x ∧ x ≤ 1 := fun x hx => by
    have hz2 : (0 : ℤ) ≤ 2 := (by exact Int.natCast_nonneg 2 : (0 : ℤ) ≤ 2)
    have h4 : ∀ y : ℤ, 2 ≤ y → 4 ≤ y * y := fun y hy => Int.mul_le_mul hy hy hz2 (Int.le_trans hz2 hy)
    constructor
    · rcases Int.le_total (-1) x with h | h
      · exact h
      · rcases Int.lt_or_eq_of_le h with hlt | heq
        · have hle2 : 2 ≤ -x := by
            have ha := Int.neg_le_neg (Int.add_le_add_right (Int.add_one_le_of_lt hlt) (-1))
            rw [show -(x + 1 + -1) = -x by ring, show -((-1 : ℤ) + -1) = 2 by rfl] at ha
            exact ha
          have h4x := Int.le_trans (Int.neg_mul_neg x x ▸ h4 (-x) hle2) hx
          cases h4x
        · rw [heq]
    · rcases Int.le_total x 1 with h | h
      · exact h
      · rcases Int.lt_or_eq_of_le h with hlt | heq
        · have h2x := Int.le_trans (h4 x (by have ha := Int.add_one_le_of_lt hlt; rwa [show (1 : ℤ) + 1 = 2 by rfl] at ha)) hx
          cases h2x
        · rw [heq]
  constructor
  · intro hns; unfold gaussNormSq at hns
    have hre_sq : u.re * u.re ≤ 1 := by
      have ha := Int.add_le_add_left (hsq_nn u.im) (u.re * u.re)
      rwa [Int.add_zero, hns] at ha
    have him_sq : u.im * u.im ≤ 1 := by
      have ha := Int.add_le_add_right (hsq_nn u.re) (u.im * u.im)
      rwa [Int.zero_add, hns] at ha
    have hre := int_le_one_cases (hle1_of_sq u.re hre_sq).1 (hle1_of_sq u.re hre_sq).2
    have him := int_le_one_cases (hle1_of_sq u.im him_sq).1 (hle1_of_sq u.im him_sq).2
    rcases hre with h1 | h1 | h1 <;> rcases him with h2 | h2 | h2 <;>
      first | (rw [h1, h2] at hns; first | cases (show (0 : ℤ) = 1 from hns) | cases (show (2 : ℤ) = 1 from hns)) |
        (left; ext <;> [ (rw [h1]; rfl); (rw [h2]; rfl) ]) | (right; left; ext <;> [ (rw [h1]; rfl); (rw [h2]; rfl) ]) |
        (right; right; left; ext <;> [ (rw [h1]; rfl); (rw [h2]; rfl) ]) | (right; right; right; ext <;> [ (rw [h1]; rfl); (rw [h2]; rfl) ])
  · rintro (rfl | rfl | rfl | rfl) <;> simp [gaussNormSq, gaussI]
private lemma gauss_dvd_same_normSq_q1 {δ α : GaussInt} (hδQ : gaussInPrimaryQ1 δ) (hαQ : gaussInPrimaryQ1 α) (hdvd : δ ∣ α) (hle : gaussNormSq α ≤ gaussNormSq δ) : δ = α := by
  rcases hdvd with ⟨γ, rfl⟩; have hγ_ne : γ ≠ 0 := fun h0 => by have h0r := congrArg GaussInt.re (show δ * γ = 0 by rw [h0, mul_zero]); simp only [gauss_zero_re] at h0r; exact Int.lt_irrefl 0 (h0r ▸ hαQ.1)
  have hδ_pos : 0 < gaussNormSq δ := by
    unfold gaussNormSq
    have him_nn : 0 ≤ δ.im * δ.im := Int.mul_nonneg hδQ.2 hδQ.2
    have hre_pos : 0 < δ.re * δ.re := Int.mul_pos hδQ.1 hδQ.1
    have ha := Int.add_lt_add_of_lt_of_le hre_pos him_nn
    rwa [Int.add_zero] at ha
  have hγ_pos := (gaussNormSq_pos_iff γ).mpr hγ_ne; rw [gaussNormSq_mul] at hle
  rcases (gaussNormSq_eq_one_iff γ).mp (by nlinarith) with rfl | rfl | rfl | rfl; · ring
  · exfalso; have hre := hαQ.1; simp only [mul_neg, mul_one, gauss_neg_re] at hre; linarith [hδQ.1]
  · exfalso; have hre := hαQ.1; change 0 < (δ * gaussI).re at hre; rw [gauss_mul_re] at hre; simp only [gaussI, mul_zero, mul_one, zero_sub] at hre; linarith [hδQ.2]
  · exfalso; have him := hαQ.2; rw [show δ * -gaussI = ⟨δ.im, -δ.re⟩ by ext <;> simp [gaussI]] at him; simp only at him; linarith [hδQ.1]
def gaussPrimaryPrimeCutoffBox (α : GaussInt) : Finset GaussInt :=
  let r : ℤ := (isqrtExec (isqrtExec (gaussNormSq α).toNat) : ℤ)
  (Finset.Icc (1 : ℤ) r ×ˢ Finset.Icc (0 : ℤ) r).image (fun p => (⟨p.1, p.2⟩ : GaussInt))

theorem isGaussPrimaryPrime_iff_box (α : GaussInt) :
    isGaussPrimaryPrime α ↔
      gaussInPrimaryQ1 α ∧ 2 ≤ gaussNormSq α ∧
      ∀ δ ∈ gaussPrimaryPrimeCutoffBox α,
        gaussInPrimaryQ1 δ → 2 ≤ gaussNormSq δ → gaussNormSq δ * gaussNormSq δ ≤ gaussNormSq α → ¬ (δ ∣ α) := by
  constructor
  · intro hpr
    exact ⟨hpr.1, hpr.2.1, fun δ _ hδQ hδ2 hsq => (gaussPrime_iff_squareCutoff hpr.1 hpr.2.1).mp hpr δ hδQ hδ2 hsq⟩
  · rintro ⟨hαQ, hα2, hbox⟩
    rw [gaussPrime_iff_squareCutoff hαQ hα2]
    intro δ hδQ hδ2 hsq hdvd
    have hmem : δ ∈ gaussPrimaryPrimeCutoffBox α := by
      set n : ℕ := (gaussNormSq α).toNat
      set m : ℕ := isqrtExec n
      set r : ℕ := isqrtExec m
      have hn_eq : (n : ℤ) = gaussNormSq α := Int.toNat_of_nonneg (by linarith)
      have hm_lt : (n : ℤ) < ((m : ℤ) + 1) * ((m : ℤ) + 1) := by
        exact_mod_cast (isqrtExec_spec n).2
      have hr_lt : (m : ℤ) < ((r : ℤ) + 1) * ((r : ℤ) + 1) := by
        exact_mod_cast (isqrtExec_spec m).2
      have hδ_le_m : gaussNormSq δ ≤ (m : ℤ) := by
        by_contra hgt
        have hm1 : (m : ℤ) + 1 ≤ gaussNormSq δ := Int.add_one_le_of_lt (lt_of_not_ge hgt)
        nlinarith
      have hre_le : δ.re ≤ (r : ℤ) := by
        by_contra hgt
        have hr1 : (r : ℤ) + 1 ≤ δ.re := Int.add_one_le_of_lt (lt_of_not_ge hgt)
        unfold gaussNormSq at hδ_le_m
        nlinarith [mul_self_nonneg δ.im]
      have him_le : δ.im ≤ (r : ℤ) := by
        by_contra hgt
        have hr1 : (r : ℤ) + 1 ≤ δ.im := Int.add_one_le_of_lt (lt_of_not_ge hgt)
        unfold gaussNormSq at hδ_le_m
        nlinarith [mul_self_nonneg δ.re]
      exact Finset.mem_image.mpr ⟨(δ.re, δ.im),
        Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨Int.add_one_le_of_lt hδQ.1, hre_le⟩,
          Finset.mem_Icc.mpr ⟨hδQ.2, him_le⟩⟩, by ext <;> rfl⟩
    exact hbox δ hmem hδQ hδ2 hsq hdvd

instance instDecidableIsGaussPrimaryPrime : DecidablePred isGaussPrimaryPrime := fun α =>
  decidable_of_iff _ (isGaussPrimaryPrime_iff_box α).symm

private lemma exists_squareCutoff_divisor_of_not_prime {α : GaussInt}
    (hQ : gaussInPrimaryQ1 α) (h2 : 2 ≤ gaussNormSq α) (hnp : ¬ isGaussPrimaryPrime α) :
    ∃ δ : GaussInt, gaussInPrimaryQ1 δ ∧ 2 ≤ gaussNormSq δ ∧ gaussNormSq δ * gaussNormSq δ ≤ gaussNormSq α ∧ δ ∣ α := by
  let S := (gaussPrimaryPrimeCutoffBox α).filter (fun δ =>
    gaussInPrimaryQ1 δ ∧ 2 ≤ gaussNormSq δ ∧ gaussNormSq δ * gaussNormSq δ ≤ gaussNormSq α ∧ δ ∣ α)
  have hne : S.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; intro hemp; apply hnp
    rw [isGaussPrimaryPrime_iff_box]; refine ⟨hQ, h2, fun δ hδm hδQ hδ2 hsq hdvd => ?_⟩
    have hmem : δ ∈ S := Finset.mem_filter.mpr ⟨hδm, hδQ, hδ2, hsq, hdvd⟩
    rw [hemp] at hmem; simp at hmem
  obtain ⟨δ, hδ⟩ := hne
  exact ⟨δ, (Finset.mem_filter.mp hδ).2⟩

private lemma exists_gaussPrimaryPrime_dvd_aux : ∀ (n : ℕ) (z : GaussInt), (gaussNormSq z).toNat = n →
    gaussInPrimaryQ1 z → 2 ≤ gaussNormSq z → ∃ π : GaussInt, isGaussPrimaryPrime π ∧ π ∣ z ∧ gaussNormSq π ≤ gaussNormSq z := by
  intro n; induction n using Nat.strong_induction_on with | ind n ih =>
    intro z hn hzQ hz2; by_cases hpr : isGaussPrimaryPrime z; · exact ⟨z, hpr, dvd_refl z, le_rfl⟩
    obtain ⟨δ, hδQ, hδ2, _, hdvd⟩ := exists_squareCutoff_divisor_of_not_prime hzQ hz2 hpr
    have hδ_lt : gaussNormSq δ < gaussNormSq z := by nlinarith
    obtain ⟨π, hπ, hπδ, hπ_le⟩ := ih _ (by rw [← hn, ← Int.ofNat_lt, Int.toNat_of_nonneg (by linarith), Int.toNat_of_nonneg (by linarith)]; exact hδ_lt) δ rfl hδQ hδ2
    exact ⟨π, hπ, dvd_trans hπδ hdvd, hπ_le.trans hδ_lt.le⟩
theorem exists_gaussPrimaryPrime_dvd {z : GaussInt} (hz2 : 2 ≤ gaussNormSq z) : ∃ π : GaussInt, isGaussPrimaryPrime π ∧ π ∣ z ∧ gaussNormSq π ≤ gaussNormSq z := by
  have hdec := gaussPrimaryDecompose ((gaussNormSq_pos_iff z).mp (by linarith))
  have hns : gaussNormSq (gaussPrimaryPart z) = gaussNormSq z := by have := congrArg gaussNormSq hdec.2.2; rw [gaussNormSq_mul, hdec.1, one_mul] at this; exact this
  obtain ⟨π, hπ, hπd, hπ_le⟩ := exists_gaussPrimaryPrime_dvd_aux _ (gaussPrimaryPart z) rfl hdec.2.1 (hns ▸ hz2)
  exact ⟨π, hπ, dvd_trans hπd ⟨gaussPrimaryUnit z, by rw [mul_comm]; exact hdec.2.2.symm⟩, hπ_le.trans hns.le⟩
private lemma gaussPrimaryPrime_of_normSq_prime {π : GaussInt} (hπQ : gaussInPrimaryQ1 π) {p : ℕ} (hp : Nat.Prime p) (hns : gaussNormSq π = (p : ℤ)) : isGaussPrimaryPrime π := by
  rw [gaussPrime_iff_squareCutoff hπQ (by rw [hns]; exact_mod_cast hp.two_le)]; intro δ _ hδ2 hsq ⟨γ, hγ⟩
  have hmul : (p : ℤ) = gaussNormSq δ * gaussNormSq γ := by rw [← hns, hγ, gaussNormSq_mul]
  rcases hp.eq_one_or_self_of_dvd _ ⟨(gaussNormSq γ).toNat, by rw [← Int.ofNat_inj, Nat.cast_mul, Int.toNat_of_nonneg (gaussNormSq_nonneg δ), Int.toNat_of_nonneg (gaussNormSq_nonneg γ), ← hmul]⟩ with h1 | hp_eq
  · linarith [show gaussNormSq δ = 1 by rw [← Int.toNat_of_nonneg (gaussNormSq_nonneg δ), h1]; rfl]
  · have hδ_eq : gaussNormSq δ = (p : ℤ) := by rw [← Int.toNat_of_nonneg (gaussNormSq_nonneg δ), hp_eq]
    have hp2 : (2 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp.two_le
    rw [hns, hδ_eq] at hsq; nlinarith
private lemma dvd_prime_sq_eq_prime {p : ℕ} (hp : Nat.Prime p) {δ : GaussInt} (hδ2 : 2 ≤ gaussNormSq δ) (hsq : gaussNormSq δ * gaussNormSq δ ≤ (p : ℤ) * (p : ℤ)) (hdvd : δ ∣ ⟨(p : ℤ), 0⟩) : gaussNormSq δ = (p : ℤ) := by
  rcases hdvd with ⟨γ, hγ⟩; have hmul : (p : ℤ) * (p : ℤ) = gaussNormSq δ * gaussNormSq γ := by have h := congrArg gaussNormSq hγ; rw [gaussNormSq_mul] at h; simpa [gaussNormSq] using h
  set d := (gaussNormSq δ).toNat; have hd2 : 2 ≤ d := by exact_mod_cast (by rwa [Int.toNat_of_nonneg (by linarith)] : 2 ≤ (d : ℤ))
  have hd_le : d ≤ p := by have : d * d ≤ p * p := by rw [← Int.ofNat_le, Nat.cast_mul, Int.toNat_of_nonneg (by linarith)]; exact hsq
                           nlinarith
  have hd_dvd : d ∣ p * p := Int.ofNat_dvd.mp (by dsimp only [d]; rw [Int.toNat_of_nonneg (by linarith)]; exact ⟨gaussNormSq γ, by push_cast; exact hmul⟩)
  have hd_min := Nat.minFac_prime (by linarith : d ≠ 1); have hm_eq := (hp.eq_one_or_self_of_dvd d.minFac ((hd_min.dvd_mul.mp (dvd_trans (Nat.minFac_dvd d) hd_dvd)).elim id id)).resolve_left hd_min.ne_one
  have hdp : d = p := le_antisymm hd_le (hm_eq ▸ Nat.minFac_le (by linarith))
  rw [← Int.toNat_of_nonneg (by linarith : 0 ≤ gaussNormSq δ)]; exact congrArg Nat.cast hdp

theorem fermat_two_squares_of_prime_mod4_eq1 {p : ℕ} (hp : Nat.Prime p) (hp4 : p % 4 = 1) : ∃ π : GaussInt, isGaussPrimaryPrime π ∧ gaussNormSq π = (p : ℤ) := by
  have : Fact p.Prime := ⟨hp⟩; have hsq : (((p - 1) / 2).factorial : ZMod p) ^ 2 = -1 := by simpa using ZMod.half_factorial_sq_eq_neg_one (by rw [hp4]; norm_num)
  set x : ℤ := (Nat.factorial ((p - 1) / 2) : ℤ)
  have hdvd_z := (ZMod.intCast_zmod_eq_zero_iff_dvd (x * x + 1) p).mp (by push_cast [x]; rw [← pow_two, hsq, neg_add_cancel])
  have hnot_pr : ¬ isGaussPrimaryPrime ⟨(p : ℤ), 0⟩ := fun hpr => by
    have hdvd_g : (⟨(p : ℤ), 0⟩ : GaussInt) ∣ ⟨x, 1⟩ * ⟨x, -1⟩ := by rcases hdvd_z with ⟨k, hk⟩; exact ⟨⟨k, 0⟩, by ext <;> simp [hk]⟩
    have hp2' : (2 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp.two_le
    rcases gaussPrimaryPrime_dvd_mul hpr hdvd_g with ⟨q, hq⟩ | ⟨q, hq⟩
    · have him := congrArg GaussInt.im hq; simp at him; have h1 : (p : ℤ) ∣ 1 := ⟨q.im, him⟩; linarith [Int.le_of_dvd (by norm_num) h1]
    · have him := congrArg GaussInt.im hq; simp at him; have h1 : (p : ℤ) ∣ 1 := ⟨-q.im, by linarith⟩; linarith [Int.le_of_dvd (by norm_num) h1]
  obtain ⟨π, hπQ, hπ2, hπ_sq, hdvd⟩ := exists_squareCutoff_divisor_of_not_prime ⟨Int.natCast_pos.mpr hp.pos, le_rfl⟩ (by unfold gaussNormSq; nlinarith [hp.two_le]) hnot_pr
  have hns_eq := dvd_prime_sq_eq_prime hp hπ2 (by unfold gaussNormSq at hπ_sq ⊢; simpa using hπ_sq) hdvd
  exact ⟨π, gaussPrimaryPrime_of_normSq_prime hπQ hp hns_eq, hns_eq⟩

def GaussArithPulsePrimeSet : Set GaussInt := {α | gaussInPrimaryQ1 α ∧ 2 ≤ gaussNormSq α ∧ ∀ π, gaussInPrimaryQ1 π → 2 ≤ gaussNormSq π → gaussNormSq π * gaussNormSq π ≤ gaussNormSq α → bPulseGauss π α = 0}
def gaussLexLe (x y : GaussInt) : Prop := gaussNormSq x < gaussNormSq y ∨ (gaussNormSq x = gaussNormSq y ∧ (x.re < y.re ∨ (x.re = y.re ∧ x.im ≤ y.im)))
def IsGaussFirstOwner (π α : GaussInt) : Prop := gaussInPrimaryQ1 π ∧ 2 ≤ gaussNormSq π ∧ π ∣ α ∧ ∀ δ, gaussInPrimaryQ1 δ → 2 ≤ gaussNormSq δ → δ ∣ α → gaussLexLe π δ
def GaussFirstOwnerPrimeSet : Set GaussInt := {α | IsGaussFirstOwner α α}
def gaussBaseWheel : GaussInt := ⟨-5, 5⟩
def gaussWheelPrimes : List GaussInt := [⟨1, 1⟩, ⟨2, 1⟩, ⟨1, 2⟩]
def GaussPrefixWaveSqCutoffSet : Set GaussInt := {α | gaussInPrimaryQ1 α ∧ 2 ≤ gaussNormSq α ∧ (α ∈ gaussWheelPrimes ∨ ∀ wp ∈ gaussWheelPrimes, bPulseGauss wp (gaussQRSignature α gaussBaseWheel).remainder = 0) ∧ ∀ π, isGaussPrimaryPrime π → π ∉ gaussWheelPrimes → gaussNormSq π * gaussNormSq π ≤ gaussNormSq α → bPulseGauss π α = 0}
def GaussTDMEndpointPulseSet : Set GaussInt := {α | gaussInPrimaryQ1 α ∧ 2 ≤ gaussNormSq α ∧ ∀ π, gaussInPrimaryQ1 π → 2 ≤ gaussNormSq π → gaussNormSq π * gaussNormSq π ≤ gaussNormSq α → ∀ W : GaussWaveShearQuotientWitness, W.δ = π → W.cardinal = α → ¬ W.isZeroFiberHit}
def GaussRationalSplitLiftSet : Set GaussInt := {α | gaussInPrimaryQ1 α ∧ (α = ⟨1, 1⟩ ∨ (∃ p : ℕ, Nat.Prime p ∧ p % 4 = 3 ∧ α = ⟨(p : ℤ), 0⟩) ∨ (∃ p : ℕ, Nat.Prime p ∧ p % 4 = 1 ∧ gaussNormSq α = (p : ℤ)))}

private lemma gaussWheelPrimes_spec : ∀ wp ∈ gaussWheelPrimes, isGaussPrimaryPrime wp ∧ wp ∣ gaussBaseWheel := by
  intro wp hwp; simp only [gaussWheelPrimes, List.mem_cons, List.not_mem_nil, or_false] at hwp; rcases hwp with rfl | rfl | rfl
  · exact ⟨gaussPrimaryPrime_of_normSq_prime ⟨by norm_num, by norm_num⟩ (p := 2) (by norm_num) (by unfold gaussNormSq; norm_num), ⟨⟨0, 5⟩, by ext <;> simp [gaussBaseWheel]⟩⟩
  · exact ⟨gaussPrimaryPrime_of_normSq_prime ⟨by norm_num, by norm_num⟩ (p := 5) (by norm_num) (by unfold gaussNormSq; norm_num), ⟨⟨-1, 3⟩, by ext <;> simp [gaussBaseWheel]⟩⟩
  · exact ⟨gaussPrimaryPrime_of_normSq_prime ⟨by norm_num, by norm_num⟩ (p := 5) (by norm_num) (by unfold gaussNormSq; norm_num), ⟨⟨1, 3⟩, by ext <;> simp [gaussBaseWheel]⟩⟩

private lemma gaussInertPrime_isGaussPrimaryPrime {p : ℕ} (hp : Nat.Prime p) (hp3 : p % 4 = 3) : isGaussPrimaryPrime ⟨(p : ℤ), 0⟩ := by
  rw [gaussPrime_iff_squareCutoff ⟨Int.natCast_pos.mpr hp.pos, le_rfl⟩ (by unfold gaussNormSq; nlinarith [hp.two_le])]
  intro δ _ hδ2 hsq hdvd; exact rational_to_imaginary_omega2_and_inert_witnesses.2.2.2 p hp3 δ.re δ.im (dvd_prime_sq_eq_prime hp hδ2 (by unfold gaussNormSq at hsq ⊢; simpa using hsq) hdvd)

private lemma odd_prime_mod4_cases {p : ℕ} (hodd : Odd p) : p % 4 = 1 ∨ p % 4 = 3 := by
  have hlt4 : p % 4 < 4 := Nat.mod_lt p (by positivity)
  have h12 : p % 2 = (p % 4) % 2 := by
    conv_lhs => rw [← Nat.div_add_mod p 4, show 4 * (p / 4) + p % 4 = p % 4 + 2 * (2 * (p / 4)) by ring, Nat.add_mul_mod_self_left]
  rw [Nat.odd_iff.mp hodd] at h12
  match hm : p % 4 with | 0 => rw [hm] at h12; norm_num at h12 | 1 => exact Or.inl rfl | 2 => rw [hm] at h12; norm_num at h12 | 3 => exact Or.inr rfl | k + 4 => rw [hm] at hlt4; linarith

theorem gauss_five_way_law1_single_carrier_lock :
    GaussArithPulsePrimeSet = {α : GaussInt | isGaussPrimaryPrime α} ∧ GaussFirstOwnerPrimeSet = {α : GaussInt | isGaussPrimaryPrime α} ∧
    GaussPrefixWaveSqCutoffSet = {α : GaussInt | isGaussPrimaryPrime α} ∧ GaussTDMEndpointPulseSet = {α : GaussInt | isGaussPrimaryPrime α} ∧
    GaussRationalSplitLiftSet = {α : GaussInt | isGaussPrimaryPrime α} := by
  have hW0 : gaussBaseWheel ≠ 0 := fun h0 => by have := congrArg GaussInt.re h0; simp [gaussBaseWheel] at this
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · ext α; exact ⟨fun ⟨hQ, h2, hcut⟩ => (gaussPrime_iff_squareCutoff hQ h2).mpr fun δ hδQ hδ2 hsq => (bPulseGauss_eq_zero_iff_not_dvd ((gaussNormSq_pos_iff δ).mp (by linarith))).mp (hcut δ hδQ hδ2 hsq),
      fun hpr => ⟨hpr.1, hpr.2.1, fun π hπQ hπ2 hsq => (bPulseGauss_eq_zero_iff_not_dvd ((gaussNormSq_pos_iff π).mp (by linarith))).mpr ((gaussPrime_iff_squareCutoff hpr.1 hpr.2.1).mp hpr π hπQ hπ2 hsq)⟩⟩
  · ext α; exact ⟨fun ⟨hQ, h2, _, hmin⟩ => ⟨hQ, h2, fun δ hδQ hδ2 hdvd => gauss_dvd_same_normSq_q1 hδQ hQ hdvd (by rcases hmin δ hδQ hδ2 hdvd with h | ⟨h, _⟩ <;> linarith)⟩,
      fun hpr => ⟨hpr.1, hpr.2.1, dvd_refl α, fun δ hδQ hδ2 hdvd => by rw [hpr.2.2 δ hδQ hδ2 hdvd]; exact Or.inr ⟨rfl, Or.inr ⟨rfl, le_rfl⟩⟩⟩⟩
  · ext α; constructor
    · rintro ⟨hQ, h2, hwheel, hcut⟩; by_contra hnp
      obtain ⟨δ, _, hδ2, _, hδα⟩ := exists_squareCutoff_divisor_of_not_prime hQ h2 hnp
      obtain ⟨π, hπ, hπδ, _⟩ := exists_gaussPrimaryPrime_dvd hδ2
      have hπα := dvd_trans hπδ hδα; have hπ_sq : gaussNormSq π * gaussNormSq π ≤ gaussNormSq α := by nlinarith [hπ.2.1, gaussNormSq_nonneg π]
      have hπ_ne := (gaussNormSq_pos_iff π).mp (by linarith [hπ.2.1]); by_cases hmem : π ∈ gaussWheelPrimes
      · rcases hwheel with hα_w | hrem_0; · exact hnp (gaussWheelPrimes_spec α hα_w).1
        have hrec_w : gaussBaseWheel * (gaussQRSignature α gaussBaseWheel).quotient + (gaussQRSignature α gaussBaseWheel).remainder = α := by rw [mul_comm]; exact gaussQRSignature_reconstruct hW0 (α := α)
        exact (bPulseGauss_eq_zero_iff_not_dvd hπ_ne).mp (hrem_0 π hmem) ((gauss_wave0_coprime_slot_freeze (gaussWheelPrimes_spec π hmem).2).mp (hrec_w.symm ▸ hπα))
      · exact ((bPulseGauss_eq_zero_iff_not_dvd hπ_ne).mp (hcut π hπ hmem hπ_sq)) hπα
    · intro hpr; refine ⟨hpr.1, hpr.2.1, ?_, fun π hπ _ hsq => (bPulseGauss_eq_zero_iff_not_dvd ((gaussNormSq_pos_iff π).mp (by linarith [hπ.2.1]))).mpr ((gaussPrime_iff_squareCutoff hpr.1 hpr.2.1).mp hpr π hπ.1 hπ.2.1 hsq)⟩
      by_cases hmem : α ∈ gaussWheelPrimes; · exact Or.inl hmem
      right; intro wp hwp; obtain ⟨hwp_pr, hwpW⟩ := gaussWheelPrimes_spec wp hwp; rw [bPulseGauss_eq_zero_iff_not_dvd ((gaussNormSq_pos_iff wp).mp (by linarith [hwp_pr.2.1]))]; intro hdvd_rem
      have hrec_w : gaussBaseWheel * (gaussQRSignature α gaussBaseWheel).quotient + (gaussQRSignature α gaussBaseWheel).remainder = α := by rw [mul_comm]; exact gaussQRSignature_reconstruct hW0 (α := α)
      exact hmem (hpr.2.2 wp hwp_pr.1 hwp_pr.2.1 (hrec_w ▸ (gauss_wave0_coprime_slot_freeze hwpW).mpr hdvd_rem) ▸ hwp)
  · ext α; constructor
    · rintro ⟨hQ, h2, htdm⟩; refine (gaussPrime_iff_squareCutoff hQ h2).mpr fun π hπQ hπ2 hsq hdvd => ?_
      obtain ⟨W, _, hδ, hcard, _, _, _, _⟩ := mkGaussWaveShearQuotientWitness gaussBaseWheel hW0 π ((gaussNormSq_pos_iff π).mp (by linarith)) α; exact htdm π hπQ hπ2 hsq W hδ hcard ((gauss_zeroFiberHit_iff_dvd W).mpr (hδ ▸ hcard ▸ hdvd))
    · intro hpr; exact ⟨hpr.1, hpr.2.1, fun π hπQ hπ2 hsq W hδ hcard hhit => (gaussPrime_iff_squareCutoff hpr.1 hpr.2.1).mp hpr π hπQ hπ2 hsq (hδ ▸ hcard ▸ (gauss_zeroFiberHit_iff_dvd W).mp hhit)⟩
  · ext α; constructor
    · rintro ⟨hQ, rfl | ⟨p, hp, hp3, rfl⟩ | ⟨p, hp, _, hns⟩⟩
      · exact gaussPrimaryPrime_of_normSq_prime hQ (p := 2) (by norm_num) (by unfold gaussNormSq; norm_num)
      · exact gaussInertPrime_isGaussPrimaryPrime hp hp3
      · exact gaussPrimaryPrime_of_normSq_prime hQ hp hns
    · intro hpr; refine ⟨hpr.1, ?_⟩; set n := (gaussNormSq α).toNat; have hn2 : 2 ≤ n := by exact_mod_cast (by rw [Int.toNat_of_nonneg (by linarith [hpr.2.1])]; exact hpr.2.1 : 2 ≤ (n : ℤ))
      set p := n.minFac; have hp := Nat.minFac_prime (by linarith)
      have hp_dvd_g : (⟨(p : ℤ), 0⟩ : GaussInt) ∣ α * gaussConj α := by
        have hd : (p : ℤ) ∣ gaussNormSq α := by have h := Int.ofNat_dvd.mpr (Nat.minFac_dvd n); rwa [Int.toNat_of_nonneg (by linarith [hpr.2.1])] at h
        rcases hd with ⟨k, hk⟩; exact ⟨⟨k, 0⟩, by rw [gauss_mul_conj_eq]; ext <;> simp [hk]⟩
      rcases hp.eq_two_or_odd' with hp2 | hodd
      · left; have h11 := (gaussWheelPrimes_spec ⟨1, 1⟩ List.mem_cons_self).1; have hp2' : p = 2 := hp2; rw [hp2'] at hp_dvd_g
        have h11_dvd : (⟨1, 1⟩ : GaussInt) ∣ α := by
          rcases gaussPrimaryPrime_dvd_mul h11 (dvd_trans ⟨⟨1, -1⟩, by ext <;> simp⟩ hp_dvd_g) with h | ⟨q, hq⟩; · exact h
          have hc := congrArg gaussConj hq; rw [gaussConj_involutive, gaussConj_mul] at hc
          exact ⟨(-gaussI) * gaussConj q, by rw [hc, show gaussConj ⟨1, 1⟩ = ⟨1, 1⟩ * (-gaussI) by ext <;> simp [gaussConj, gaussI]]; ring⟩
        exact (hpr.2.2 ⟨1, 1⟩ ⟨by norm_num, by norm_num⟩ (by unfold gaussNormSq; norm_num) h11_dvd).symm
      · rcases odd_prime_mod4_cases hodd with hp1 | hp3
        · right; right; obtain ⟨π, hπ, hπ_ns⟩ := fermat_two_squares_of_prime_mod4_eq1 hp hp1; refine ⟨p, hp, hp1, ?_⟩
          rcases gaussPrimaryPrime_dvd_mul hπ (dvd_trans ⟨gaussConj π, by rw [gauss_mul_conj_eq, hπ_ns]⟩ hp_dvd_g) with h | ⟨q, hq⟩
          · rw [← hpr.2.2 π hπ.1 hπ.2.1 h, hπ_ns]
          · have hπc_ne : gaussConj π ≠ 0 := fun h0 => by have := congrArg gaussNormSq h0; rw [show gaussNormSq (gaussConj π) = gaussNormSq π by unfold gaussNormSq gaussConj; ring, hπ_ns] at this; simp [gaussNormSq] at this; linarith [hp.pos]
            have hdec := gaussPrimaryDecompose hπc_ne; set π' := gaussPrimaryPart (gaussConj π); have hns_c : gaussNormSq (gaussConj π) = gaussNormSq π := by unfold gaussNormSq gaussConj; ring
            have hπ'_ns : gaussNormSq π' = (p : ℤ) := by have h1 := congrArg gaussNormSq hdec.2.2; rw [gaussNormSq_mul, hdec.1, one_mul] at h1; rw [h1, hns_c, hπ_ns]
            have hc := congrArg gaussConj hq; rw [gaussConj_involutive, gaussConj_mul] at hc
            have hπ'α : π' ∣ α := ⟨gaussPrimaryUnit (gaussConj π) * gaussConj q, by calc α = gaussConj π * gaussConj q := hc
              _ = (gaussPrimaryUnit (gaussConj π) * π') * gaussConj q := by rw [hdec.2.2]
              _ = π' * (gaussPrimaryUnit (gaussConj π) * gaussConj q) := by ring⟩
            rw [← hpr.2.2 π' hdec.2.1 (by rw [hπ'_ns]; exact_mod_cast hp.two_le) hπ'α, hπ'_ns]
        · right; left; have hpinert := gaussInertPrime_isGaussPrimaryPrime hp hp3; refine ⟨p, hp, hp3, (hpr.2.2 ⟨(p : ℤ), 0⟩ hpinert.1 hpinert.2.1 ?_).symm⟩
          rcases gaussPrimaryPrime_dvd_mul hpinert hp_dvd_g with h | ⟨q, hq⟩; · exact h
          have hc := congrArg gaussConj hq; rw [gaussConj_involutive, gaussConj_mul] at hc; exact ⟨gaussConj q, by rwa [show gaussConj ⟨(p : ℤ), 0⟩ = ⟨(p : ℤ), 0⟩ by ext <;> simp [gaussConj]] at hc⟩

theorem conjugate_normSq_boundary_nonstrike_witness : gaussNormSq ⟨1, 2⟩ ^ 2 = gaussNormSq ⟨3, 4⟩ ∧ bPulseGauss ⟨1, 2⟩ ⟨3, 4⟩ = 0 ∧ bPulseGauss ⟨2, 1⟩ ⟨3, 4⟩ = 1 := by
  refine ⟨by norm_num [gaussNormSq], ?_, ?_⟩ <;> (unfold bPulseGauss bPulseℤ gaussNormSq gaussConj; norm_num)

-- SECTION 3: DUAL 2D PRIMORIALS, PREFIX-ONLY SELECTOR & EUCLID HORIZON
def GaussCoprime (α β : GaussInt) : Prop := ∀ δ : GaussInt, δ ∣ α → δ ∣ β → gaussNormSq δ = 1
def gaussPrimaryDivisorBox (β : GaussInt) : Finset GaussInt :=
  let B : ℤ := gaussNormSq β
  (Finset.Icc (1 : ℤ) B ×ˢ Finset.Icc (0 : ℤ) B).image (fun p => (⟨p.1, p.2⟩ : GaussInt))
theorem gaussCoprime_iff_box {α β : GaussInt} (hβ : β ≠ 0) :
    GaussCoprime α β ↔
      ∀ π ∈ gaussPrimaryDivisorBox β, isGaussPrimaryPrime π → ¬ (π ∣ α ∧ π ∣ β) := by
  constructor
  · intro hcop π _ hπ ⟨hπα, hπβ⟩
    have h1 := hcop π hπα hπβ
    linarith [hπ.2.1]
  · intro hall δ hδα hδβ
    have hδ_ne : δ ≠ 0 := fun h0 => hβ (by rw [h0, zero_dvd_iff] at hδβ; exact hδβ)
    have hδ_pos := (gaussNormSq_pos_iff δ).mpr hδ_ne
    by_contra hne
    have hδ2 : 2 ≤ gaussNormSq δ := Int.add_one_le_of_lt (lt_of_le_of_ne hδ_pos (Ne.symm hne))
    obtain ⟨π, hπ, hπδ, _⟩ := exists_gaussPrimaryPrime_dvd hδ2
    have hπα := dvd_trans hπδ hδα
    have hπβ := dvd_trans hπδ hδβ
    have hmem : π ∈ gaussPrimaryDivisorBox β := by
      rcases hπβ with ⟨k, hk⟩
      have hk_ne : k ≠ 0 := fun h0 => hβ (by rw [hk, h0, mul_zero])
      have hk1 : 1 ≤ gaussNormSq k := (gaussNormSq_pos_iff k).mpr hk_ne
      have hle : gaussNormSq π ≤ gaussNormSq β := by
        rw [hk, gaussNormSq_mul]; nlinarith [hπ.2.1]
      have hr1 : 1 ≤ π.re := Int.add_one_le_of_lt hπ.1.1
      have hre_le : π.re ≤ gaussNormSq β := by
        have hsq : π.re ≤ π.re * π.re := by nlinarith
        unfold gaussNormSq at hle ⊢; linarith [mul_self_nonneg π.im]
      have him_le : π.im ≤ gaussNormSq β := by
        have hsq : π.im ≤ π.im * π.im := (eq_or_lt_of_le hπ.1.2).elim (fun h0 => by rw [← h0]; norm_num) (fun hp => by have := Int.add_one_le_of_lt hp; nlinarith)
        unfold gaussNormSq at hle ⊢; linarith [mul_self_nonneg π.re]
      exact Finset.mem_image.mpr ⟨(π.re, π.im),
        Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hr1, hre_le⟩,
          Finset.mem_Icc.mpr ⟨hπ.1.2, him_le⟩⟩, by ext <;> rfl⟩
    exact hall π hmem hπ ⟨hπα, hπβ⟩
instance instDecidableGaussCoprime : DecidableRel GaussCoprime := fun α β =>
  if hβ : β = 0 then
    decidable_of_iff (gaussNormSq α = 1) (by
      subst hβ; constructor
      · intro h1 δ hδα _; rcases hδα with ⟨k, hk⟩
        have hns : gaussNormSq δ * gaussNormSq k = 1 := by rw [← gaussNormSq_mul, ← hk, h1]
        have hδ0 : δ ≠ 0 := fun h0 => by rw [h0, (gaussNormSq_eq_zero_iff 0).mpr rfl, zero_mul] at hns; norm_num at hns
        have hk0 : k ≠ 0 := fun h0 => by rw [h0, (gaussNormSq_eq_zero_iff 0).mpr rfl, mul_zero] at hns; norm_num at hns
        have h1d := (gaussNormSq_pos_iff δ).mpr hδ0; have h1k := (gaussNormSq_pos_iff k).mpr hk0
        nlinarith
      · intro hcop; exact hcop α (dvd_refl α) (dvd_zero α))
  else
    decidable_of_iff _ (gaussCoprime_iff_box hβ).symm
def gaussNormPrimorial (ps : List GaussInt) (M : ℕ) : GaussInt := (ps.map (fun π => if gaussNormSq π ≤ (M : ℤ) then π else 1)).prod
def gaussFacPrimorial (ps : List GaussInt) (M : ℕ) : GaussInt := let F_M : GaussInt := ⟨(factorialExec M : ℤ), 0⟩; (ps.map (fun π => if bPulseGauss π F_M = 1 then π else 1)).prod
private lemma prime_dvd_ite_prod_iff (P : GaussInt → Prop) [DecidablePred P] {π : GaussInt} (hπ : isGaussPrimaryPrime π) :
    ∀ l : List GaussInt, (∀ q ∈ l, isGaussPrimaryPrime q) → (π ∣ (l.map (fun q => if P q then q else 1)).prod ↔ (π ∈ l ∧ P π)) := by
  intro l hl
  have h1_nd : ¬ (π ∣ 1) := fun ⟨k, hk⟩ => by have h1 := congrArg gaussNormSq hk; rw [gaussNormSq_mul, show gaussNormSq 1 = 1 by unfold gaussNormSq; norm_num] at h1; linarith [hπ.2.1, Int.le_of_dvd (by norm_num) ⟨gaussNormSq k, h1⟩]
  induction l with | nil => simp [h1_nd] | cons q rest ih =>
    have hq := hl q List.mem_cons_self; have ih' := ih (fun x hx => hl x (List.mem_cons_of_mem q hx)); simp only [List.map_cons, List.prod_cons, List.mem_cons]; constructor
    · intro hdvd; rcases gaussPrimaryPrime_dvd_mul hπ hdvd with h1 | h2
      · by_cases hPq : P q; · rw [ite_eq_left hPq] at h1; have heq := hq.2.2 π hπ.1 hπ.2.1 h1; exact ⟨Or.inl heq, heq ▸ hPq⟩
        · rw [ite_eq_right hPq] at h1; exact absurd h1 h1_nd
      · rcases ih'.mp h2 with ⟨hm, hP⟩; exact ⟨Or.inr hm, hP⟩
    · rintro ⟨rfl | hm, hP⟩; · rw [ite_eq_left hP]; exact dvd_mul_right π _
      · exact dvd_mul_of_dvd_right (ih'.mpr ⟨hm, hP⟩) _
theorem gaussNormPrimorial_dvd_factorial {ps : List GaussInt} {M : ℕ} (hpw : ps.Pairwise (· ≠ ·)) (hpr : ∀ π ∈ ps, isGaussPrimaryPrime π) :
    gaussNormPrimorial ps M ∣ ⟨(factorialExec M : ℤ), 0⟩ := by
  unfold gaussNormPrimorial; induction ps with | nil => simp | cons π rest ih =>
    rw [List.pairwise_cons] at hpw; have hπ := hpr π List.mem_cons_self; have hrest := ih hpw.2 (fun q hq => hpr q (List.mem_cons_of_mem π hq)); simp only [List.map_cons, List.prod_cons]
    by_cases hle : gaussNormSq π ≤ (M : ℤ)
    · rw [ite_eq_left hle]; have hnn : (0 : ℤ) ≤ gaussNormSq π := by linarith [hπ.2.1]
      have hk1 : 1 ≤ (gaussNormSq π).toNat := by exact_mod_cast (by rw [Int.toNat_of_nonneg hnn]; linarith [hπ.2.1] : 1 ≤ ((gaussNormSq π).toNat : ℤ))
      have hkM : (gaussNormSq π).toNat ≤ M := by exact_mod_cast (by rwa [Int.toNat_of_nonneg hnn] : ((gaussNormSq π).toNat : ℤ) ≤ (M : ℤ))
      obtain ⟨c, hc⟩ := (factorialExec_pos_and_dvd M).2 _ hk1 hkM; have hcZ : (factorialExec M : ℤ) = gaussNormSq π * (c : ℤ) := by simpa [Int.toNat_of_nonneg hnn] using congrArg (Nat.cast : ℕ → ℤ) hc
      have hπF : π ∣ ⟨(factorialExec M : ℤ), 0⟩ := ⟨gaussConj π * ⟨(c : ℤ), 0⟩, by rw [show (⟨(factorialExec M : ℤ), 0⟩ : GaussInt) = ⟨gaussNormSq π, 0⟩ * ⟨(c : ℤ), 0⟩ by ext <;> simp [hcZ], ← gauss_mul_conj_eq, mul_assoc]⟩
      rcases hrest with ⟨q, hq⟩; rw [hq] at hπF; rcases gaussPrimaryPrime_dvd_mul hπ hπF with hbad | ⟨k, hk⟩
      · exact absurd ((prime_dvd_ite_prod_iff (fun r => gaussNormSq r ≤ (M : ℤ)) hπ rest (fun r hr => hpr r (List.mem_cons_of_mem π hr))).mp hbad).1 (fun hm => hpw.1 π hm rfl)
      · exact ⟨k, by rw [hq, hk]; ring⟩
    · rw [ite_eq_right hle, one_mul]; exact hrest
private lemma not_gaussCoprime_iff {α β : GaussInt} (hβ : β ≠ 0) : ¬ GaussCoprime α β ↔ ∃ π : GaussInt, isGaussPrimaryPrime π ∧ π ∣ α ∧ π ∣ β := by
  constructor
  · intro hnc
    let S := (gaussPrimaryDivisorBox β).filter (fun π => isGaussPrimaryPrime π ∧ π ∣ α ∧ π ∣ β)
    have hne : S.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]; intro hemp; apply hnc
      rw [gaussCoprime_iff_box hβ]; intro π hπm hπ hπαβ
      have hmem : π ∈ S := Finset.mem_filter.mpr ⟨hπm, hπ, hπαβ⟩
      rw [hemp] at hmem; simp at hmem
    obtain ⟨π, hπ⟩ := hne
    exact ⟨π, (Finset.mem_filter.mp hπ).2⟩
  · rintro ⟨π, hπ, hπα, hπβ⟩ hcop; linarith [hcop π hπα hπβ, hπ.2.1]
theorem gaussCoprime_factorial_iff_facPrimorial {ps : List GaussInt} {M : ℕ} (hpr : ∀ π ∈ ps, isGaussPrimaryPrime π)
    (hcov : ∀ π : GaussInt, isGaussPrimaryPrime π → π ∣ ⟨(factorialExec M : ℤ), 0⟩ → π ∈ ps) (α : GaussInt) :
    GaussCoprime α ⟨(factorialExec M : ℤ), 0⟩ ↔ GaussCoprime α (gaussFacPrimorial ps M) := by
  set F_M : GaussInt := ⟨(factorialExec M : ℤ), 0⟩; have hF0 : F_M ≠ 0 := fun h0 => by have := congrArg GaussInt.re h0; simp only [F_M, gauss_zero_re] at this; linarith [(factorialExec_pos_and_dvd M).1]
  have hne : ∀ l : List GaussInt, (∀ q ∈ l, isGaussPrimaryPrime q) → (l.map (fun π => if bPulseGauss π F_M = 1 then π else 1)).prod ≠ 0 := fun l hl => by
    induction l with | nil => simp; intro h0; have := congrArg GaussInt.re h0; simp at this | cons q rest ih =>
      simp only [List.map_cons, List.prod_cons]; refine mul_ne_zero ?_ (ih (fun x hx => hl x (List.mem_cons_of_mem q hx)))
      by_cases hbp : bPulseGauss q F_M = 1; · rw [ite_eq_left hbp]; exact (gaussNormSq_pos_iff q).mp (by linarith [(hl q List.mem_cons_self).2.1])
      · rw [ite_eq_right hbp]; intro h0; have := congrArg GaussInt.re h0; simp at this
  rw [← Decidable.not_iff_not, not_gaussCoprime_iff hF0, not_gaussCoprime_iff (by unfold gaussFacPrimorial; exact hne ps hpr)]; constructor
  · rintro ⟨π, hπ, hπα, hπF⟩; exact ⟨π, hπ, hπα, (prime_dvd_ite_prod_iff (fun r => bPulseGauss r F_M = 1) hπ ps hpr).mpr ⟨hcov π hπ hπF, (bPulseGauss_eq_one_iff_dvd ((gaussNormSq_pos_iff π).mp (by linarith [hπ.2.1]))).mpr hπF⟩⟩
  · rintro ⟨π, hπ, hπα, hπW⟩; exact ⟨π, hπ, hπα, (bPulseGauss_eq_one_iff_dvd ((gaussNormSq_pos_iff π).mp (by linarith [hπ.2.1]))).mp ((prime_dvd_ite_prod_iff (fun r => bPulseGauss r F_M = 1) hπ ps hpr).mp hπW).2⟩
theorem gaussPrimorial_m3_nonequiv_witness : GaussCoprime ⟨3, 0⟩ ⟨1, 1⟩ ∧ ¬ GaussCoprime ⟨3, 0⟩ ⟨6, 0⟩ := by
  refine ⟨fun δ ⟨q1, hq1⟩ ⟨q2, hq2⟩ => ?_, fun hcop => by have := hcop ⟨3, 0⟩ (dvd_refl _) ⟨⟨2, 0⟩, by ext <;> simp⟩; unfold gaussNormSq at this; norm_num at this⟩
  have h9 : gaussNormSq δ ∣ 9 := ⟨gaussNormSq q1, by have h := congrArg gaussNormSq hq1; rw [gaussNormSq_mul] at h; simpa [gaussNormSq] using h⟩
  have h2 : gaussNormSq δ ∣ 2 := ⟨gaussNormSq q2, by have h := congrArg gaussNormSq hq2; rw [gaussNormSq_mul] at h; simpa [gaussNormSq] using h⟩
  exact le_antisymm (Int.le_of_dvd (by norm_num) (by simpa using Int.dvd_sub h9 (dvd_mul_of_dvd_right h2 4))) (Int.add_one_le_of_lt ((gaussNormSq_pos_iff δ).mpr fun h0 => by rw [h0, zero_mul] at hq1; have := congrArg GaussInt.re hq1; norm_num at this))
def gaussSurvIndicator (pref : List GaussInt) (c : GaussInt) : ℤ := pref.foldl (fun acc π => acc * (if gaussNormSq π * gaussNormSq π ≤ gaussNormSq c then 1 - bPulseGauss π c else 1)) 1
def gaussNextPrimeSelector (pref : List GaussInt) (cands : ℕ → GaussInt) (idx : ℕ) : ℤ := firstSurvivorSelector (fun j => gaussSurvIndicator pref (cands j)) idx
theorem gaussPrefixNextPrimeSelector_one_hot (pref : List GaussInt) (cands : ℕ → GaussInt) (idxStar idx : ℕ) (h_hit : gaussSurvIndicator pref (cands idxStar) = 1) (h_before : ∀ j < idxStar, gaussSurvIndicator pref (cands j) = 0) :
    gaussNextPrimeSelector pref cands idx = if idx = idxStar then 1 else 0 := firstSurvivorSelector_one_hot (fun j => gaussSurvIndicator pref (cands j)) idxStar idx h_hit h_before
def gaussEuclidHorizon (W : GaussInt) : GaussInt := if 0 ≤ W.re then 1 + W else 1 - W
theorem gaussEuclidHorizon_spec {W : GaussInt} (hW : W ≠ 0) :
    1 < gaussNormSq W + 1 ∧ gaussNormSq W + 1 ≤ gaussNormSq (gaussEuclidHorizon W) ∧ GaussCoprime (gaussEuclidHorizon W) W ∧ gaussNormSq (1 - ⟨1, 1⟩) = 1 := by
  have hpos := (gaussNormSq_pos_iff W).mpr hW; refine ⟨by linarith, ?_, ?_, by unfold gaussNormSq; norm_num⟩
  · unfold gaussEuclidHorizon gaussNormSq; by_cases hre : 0 ≤ W.re
    · rw [ite_eq_left hre]; simp only [gauss_add_re, gauss_one_re, gauss_add_im, gauss_one_im, zero_add]; nlinarith
    · rw [ite_eq_right hre]; simp only [gauss_sub_re, gauss_one_re, gauss_sub_im, gauss_one_im, zero_sub]; have : W.re < 0 := not_le.mp hre; nlinarith
  · intro δ hδH hδW; have hd1 : δ ∣ 1 := by
      unfold gaussEuclidHorizon at hδH; by_cases hre : 0 ≤ W.re
      · rw [ite_eq_left hre] at hδH; simpa using dvd_sub hδH hδW
      · rw [ite_eq_right hre] at hδH; simpa using dvd_add hδH hδW
    rcases hd1 with ⟨k, hk⟩; exact le_antisymm (Int.le_of_dvd (by norm_num) ⟨gaussNormSq k, by have h := congrArg gaussNormSq hk; rw [gaussNormSq_mul] at h; simpa [gaussNormSq] using h⟩)
      (Int.add_one_le_of_lt ((gaussNormSq_pos_iff δ).mpr fun h0 => by rw [h0, zero_mul] at hk; have := congrArg GaussInt.re hk; norm_num at this))
-- SECTION 4: VORONOI PREFIX-WAVE & WAVE-CARRY TRANSPORT (`IG-GEN-GUARD-1`)
def voronoiResidue (W α : GaussInt) : GaussInt := (gaussQRSignature α W).remainder
def voronoiBoxCoords (rad : ℕ) : Finset ℤ := (Finset.range (2 * rad + 1)).image (fun k : ℕ => (k : ℤ) - (rad : ℤ))
def voronoiTileFinset (W : GaussInt) : Finset GaussInt := let cs := voronoiBoxCoords (isqrtExec (gaussNormSq W).toNat + 1); (cs ×ˢ cs).image (fun uv => voronoiResidue W ⟨uv.1, uv.2⟩)
theorem voronoiResidue_eq_iff_dvd_sub {W α β : GaussInt} (hW : W ≠ 0) : voronoiResidue W α = voronoiResidue W β ↔ W ∣ α - β := by
  unfold voronoiResidue; constructor
  · intro heq; refine ⟨(gaussQRSignature α W).quotient - (gaussQRSignature β W).quotient, ?_⟩
    have h1 := gaussQRSignature_reconstruct hW (α := α); have h2 := gaussQRSignature_reconstruct hW (α := β)
    calc α - β = ((gaussQRSignature α W).quotient * W + (gaussQRSignature α W).remainder) - ((gaussQRSignature β W).quotient * W + (gaussQRSignature β W).remainder) := by rw [h1, h2]
      _ = W * ((gaussQRSignature α W).quotient - (gaussQRSignature β W).quotient) := by rw [heq]; ring
  · rintro ⟨q, hq⟩; rw [show α = W * q + β by linear_combination hq, gaussQRSignature_add_mul hW]
theorem voronoiResidue_self {W α : GaussInt} (hW : W ≠ 0) : voronoiResidue W (voronoiResidue W α) = voronoiResidue W α := by
  rw [voronoiResidue_eq_iff_dvd_sub hW]; exact ⟨-(gaussQRSignature α W).quotient, by have hr := gaussQRSignature_reconstruct hW (α := α); unfold voronoiResidue; linear_combination hr⟩
theorem voronoiResidue_mem_voronoiTileFinset {W : GaussInt} (hW : W ≠ 0) (α : GaussInt) : voronoiResidue W α ∈ voronoiTileFinset W := by
  set r := voronoiResidue W α; set rad := isqrtExec (gaussNormSq W).toNat + 1
  have hbd := gaussQRSignature_normSq_bound α W; have hW_pos := (gaussNormSq_pos_iff W).mpr hW; have hsq_rad := (isqrtExec_spec (gaussNormSq W).toNat).2
  have hlt_rad : gaussNormSq W < (rad : ℤ) * (rad : ℤ) := by calc gaussNormSq W = ((gaussNormSq W).toNat : ℤ) := (Int.toNat_of_nonneg hW_pos.le).symm
    _ < ((rad * rad : ℕ) : ℤ) := by exact_mod_cast hsq_rad
    _ = (rad : ℤ) * (rad : ℤ) := by push_cast; ring
  have hbox : ∀ z : ℤ, z * z ≤ gaussNormSq W → z ∈ voronoiBoxCoords rad := fun z hz => by
    have hlo : -(rad : ℤ) ≤ z := by nlinarith [Int.natCast_nonneg rad]
    have hhi : z ≤ (rad : ℤ) := by nlinarith [Int.natCast_nonneg rad]
    unfold voronoiBoxCoords; rw [Finset.mem_image]
    have hidx : ((z + (rad : ℤ)).toNat : ℤ) < ((2 * rad + 1 : ℕ) : ℤ) := by rw [Int.toNat_of_nonneg (by linarith)]; push_cast; linarith
    exact ⟨(z + (rad : ℤ)).toNat, Finset.mem_range.mpr (by exact_mod_cast hidx), by rw [Int.toNat_of_nonneg (by linarith)]; ring⟩
  unfold voronoiTileFinset; rw [Finset.mem_image]; dsimp only [r, voronoiResidue]
  exact ⟨((gaussQRSignature α W).remainder.re, (gaussQRSignature α W).remainder.im), Finset.mem_product.mpr
    ⟨hbox (gaussQRSignature α W).remainder.re (by unfold gaussNormSq at hbd ⊢; nlinarith [sq_nonneg (gaussQRSignature α W).remainder.im]),
      hbox (gaussQRSignature α W).remainder.im (by unfold gaussNormSq at hbd ⊢; nlinarith [sq_nonneg (gaussQRSignature α W).remainder.re])⟩, voronoiResidue_self hW⟩
theorem voronoiResidue_eq_self_of_mem {W r : GaussInt} (hW : W ≠ 0) (hr : r ∈ voronoiTileFinset W) : voronoiResidue W r = r := by
  unfold voronoiTileFinset at hr; rcases Finset.mem_image.mp hr with ⟨_, _, rfl⟩; exact voronoiResidue_self hW
private lemma eq_of_nat_lt_dvd_sub {a b : ℕ} {D : ℤ} (ha : (a : ℤ) < D) (hb : (b : ℤ) < D) (hd : D ∣ (a : ℤ) - (b : ℤ)) : a = b := by
  rcases hd with ⟨k, hk⟩; have ha0 : (0 : ℤ) ≤ a := Int.natCast_nonneg a; have hb0 : (0 : ℤ) ≤ b := Int.natCast_nonneg b
  have hk0 : k = 0 := by by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt <;> [ (have := Int.add_one_le_of_lt hlt); (have := Int.add_one_le_of_lt hgt) ] <;> nlinarith
  exact_mod_cast (by linarith [hk0 ▸ hk] : (a : ℤ) = (b : ℤ))

theorem voronoiTileFinset_card {W : GaussInt} (hW : W ≠ 0) : (voronoiTileFinset W).card = (gaussNormSq W).toNat := by
  let g := Int.gcd W.re W.im; have hg_pos : 0 < g := Int.gcd_pos_iff.mpr (if hre : W.re = 0 then if him : W.im = 0 then False.elim (hW (by ext <;> assumption)) else Or.inr him else Or.inl hre)
  let gZ : ℤ := (g : ℤ); have hgZ_pos : 0 < gZ := Int.natCast_pos.mpr hg_pos; rcases Int.gcd_dvd_left W.re W.im with ⟨a', ha'⟩; rcases Int.gcd_dvd_right W.re W.im with ⟨b', hb'⟩
  let u := Int.gcdA W.re W.im; let v := Int.gcdB W.re W.im; have ha'_eq : W.re = gZ * a' := ha'; have hb'_eq : W.im = gZ * b' := hb'
  have hcop : a' * u + b' * v = 1 := mul_left_cancel₀ (ne_of_gt hgZ_pos) (by calc gZ * (a' * u + b' * v) = (gZ * a') * u + (gZ * b') * v := by ring
    _ = W.re * u + W.im * v := by rw [← ha'_eq, ← hb'_eq]
    _ = gZ := (Int.gcd_eq_gcd_ab W.re W.im).symm
    _ = gZ * 1 := (mul_one gZ).symm)
  let cZ : ℤ := gZ * (a' * a' + b' * b'); have hD_eq : gaussNormSq W = gZ * cZ := by unfold gaussNormSq; dsimp only [cZ]; rw [ha'_eq, hb'_eq]; ring
  have hD_pos := (gaussNormSq_pos_iff W).mpr hW; have hcZ_pos : 0 < cZ := by nlinarith
  set c := cZ.toNat; have hc_cast : (c : ℤ) = cZ := Int.toNat_of_nonneg hcZ_pos.le; have hc_pos : 0 < c := Nat.cast_lt.mp (by rw [hc_cast]; exact hcZ_pos)
  let x_raw : ℤ := v * W.re - u * W.im; let I : IdealHNF 1 := ⟨c, (x_raw % cZ).toNat, g⟩; have hI_b : (I.b : ℤ) = x_raw % cZ := Int.toNat_of_nonneg (Int.emod_nonneg _ (ne_of_gt hcZ_pos))
  have hbij : (voronoiTileFinset W).card = (hnfQuotientTile I).card := by
    refine (Finset.card_bij (fun p _ => voronoiResidue W ⟨(p.1 : ℤ), (p.2 : ℤ)⟩) (fun _ _ => voronoiResidue_mem_voronoiTileFinset hW _) ?_ ?_).symm
    · intro ⟨x1, y1⟩ hp1 ⟨x2, y2⟩ hp2 heq; unfold hnfQuotientTile at hp1 hp2; rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp1 hp2
      rcases (voronoiResidue_eq_iff_dvd_sub hW).mp heq with ⟨q, hq⟩
      have hy_eq : y1 = y2 := eq_of_nat_lt_dvd_sub (D := gZ) (Int.ofNat_lt.mpr hp1.2) (Int.ofNat_lt.mpr hp2.2) ⟨a' * q.im + b' * q.re, by have him := congrArg GaussInt.im hq; simp only [gauss_sub_im, gauss_mul_im] at him; rw [him, ha'_eq, hb'_eq]; ring⟩
      subst hy_eq; have him0 := congrArg GaussInt.im hq; simp only [gauss_sub_im, sub_self, gauss_mul_im] at him0
      have hba_q : b' * q.re + a' * q.im = 0 := (mul_eq_zero.mp (by rw [show gZ * (b' * q.re + a' * q.im) = (gZ * b') * q.re + (gZ * a') * q.im by ring, ← hb'_eq, ← ha'_eq]; linarith [him0])).resolve_left (ne_of_gt hgZ_pos)
      let k := q.re * u - q.im * v; have hq_re : q.re = k * a' := by dsimp only [k]; linear_combination -q.re * hcop + v * hba_q
      have hq_im : q.im = -k * b' := by dsimp only [k]; linear_combination -q.im * hcop + u * hba_q
      exact Prod.ext (eq_of_nat_lt_dvd_sub (D := cZ) (by rw [← hc_cast]; exact Int.ofNat_lt.mpr hp1.1) (by rw [← hc_cast]; exact Int.ofNat_lt.mpr hp2.1) ⟨k, by have hre := congrArg GaussInt.re hq; simp only [gauss_sub_re, gauss_mul_re] at hre; rw [hre, hq_re, hq_im, ha'_eq, hb'_eq]; dsimp only [cZ]; ring⟩) rfl
    · intro z hz; have hspec := hnfLatticeReduce_spec I hc_pos hg_pos z.re z.im
      let qx := (hnfLatticeReduce I z.re z.im).1; let qy := (hnfLatticeReduce I z.re z.im).2.1; let rx := (hnfLatticeReduce I z.re z.im).2.2.1; let ry := (hnfLatticeReduce I z.re z.im).2.2.2
      refine ⟨(rx.toNat, ry.toNat), hspec.2.2.2.2.2.2, ?_⟩; rw [Int.toNat_of_nonneg hspec.2.2.1, Int.toNat_of_nonneg hspec.2.2.2.2.1]; symm
      rw [← voronoiResidue_eq_self_of_mem hW hz, voronoiResidue_eq_iff_dvd_sub hW]; let q_xraw := x_raw / cZ; have hdm_x := Int.mul_ediv_add_emod x_raw cZ
      have hIb : (I.b : ℤ) = v * (gZ * a') - u * (gZ * b') - cZ * q_xraw := by rw [hI_b]; dsimp only [x_raw, q_xraw] at hdm_x ⊢; rw [← ha'_eq, ← hb'_eq]; linarith
      refine ⟨⟨qx * a' + qy * (v - q_xraw * a'), -qx * b' + qy * (u + q_xraw * b')⟩, ?_⟩; rw [voronoiResidue_eq_self_of_mem hW hz]; ext
      · simp only [gauss_sub_re, gauss_mul_re]; have h1 : qy * (I.b : ℤ) + qx * (c : ℤ) = z.re - rx := by linear_combination hspec.1
        change z.re - rx = _; rw [← h1, hc_cast, hIb, ha'_eq, hb'_eq]; dsimp only [cZ]; ring
      · simp only [gauss_sub_im, gauss_mul_im]; have h2 : qy * gZ = z.im - ry := by linear_combination hspec.2.1
        change z.im - ry = _; rw [← h2, ha'_eq, hb'_eq]; linear_combination -(qy * gZ) * hcop
  rw [hbij, hnfQuotientTile_card, idealNorm]; dsimp only [I]; rw [← Int.ofNat_inj, Nat.cast_mul, hc_cast, Int.toNat_of_nonneg hD_pos.le, hD_eq]; ring

def voronoiUnitFinset (W : GaussInt) : Finset GaussInt := (voronoiTileFinset W).filter (fun r => GaussCoprime r W)
def gaussTotient (W : GaussInt) : ℕ := (voronoiUnitFinset W).card

theorem gaussWaveCarry_transport {W' : GaussInt} (hW' : W' ≠ 0) (W a t h : GaussInt) :
    (toGaussGridCoord W' (W' * h + (a + W * t))).t_wave = h + (toGaussGridCoord W' (a + W * t)).t_wave ∧
    (toGaussGridCoord W' (W' * h + (a + W * t))).r_slot = (toGaussGridCoord W' (a + W * t)).r_slot := by
  have htw : ∀ z : GaussInt, (toGaussGridCoord W' z).t_wave = (gaussQRSignature z W').quotient := fun z => by
    unfold toGaussGridCoord; split_ifs with h0
    · exact False.elim (hW' h0)
    · dsimp only
  have hrs : ∀ z : GaussInt, (toGaussGridCoord W' z).r_slot = (gaussQRSignature z W').remainder := fun z => by
    unfold toGaussGridCoord; split_ifs with h0
    · exact False.elim (hW' h0)
    · dsimp only
  rw [htw, htw, hrs, hrs, gaussQRSignature_add_mul hW' (q := h) (x := a + W * t)]; exact ⟨rfl, rfl⟩

theorem gauss_unique_struck_tile {π W : GaussInt} (hπ : isGaussPrimaryPrime π) (hnd : ¬ (π ∣ W)) (a : GaussInt) :
    ∃! t ∈ voronoiTileFinset π, π ∣ a + W * t := by
  have hπ_ne := (gaussNormSq_pos_iff π).mp (by linarith [hπ.2.1]); obtain ⟨u, v, huv⟩ := gauss_bezout_coprime_of_not_dvd hπ hnd; set t₀ := -a * v; set t := voronoiResidue π t₀
  have ht_dvd : π ∣ a + W * t := by
    have ht₀ : π ∣ a + W * t₀ := ⟨a * u, by dsimp only [t₀]; linear_combination -a * huv⟩
    rcases ht₀ with ⟨k1, hk1⟩; rcases (voronoiResidue_eq_iff_dvd_sub hπ_ne).mp (voronoiResidue_self (α := t₀) hπ_ne).symm with ⟨k2, hk2⟩
    exact ⟨k1 - W * k2, by linear_combination hk1 - W * hk2⟩
  refine ⟨t, ⟨voronoiResidue_mem_voronoiTileFinset hπ_ne t₀, ht_dvd⟩, fun t' ⟨ht'_mem, ht'_dvd⟩ => ?_⟩
  rcases ht'_dvd with ⟨k1, hk1⟩; rcases ht_dvd with ⟨k2, hk2⟩; have hsub : π ∣ W * (t' - t) := ⟨k1 - k2, by linear_combination hk1 - hk2⟩
  have heq := (voronoiResidue_eq_iff_dvd_sub hπ_ne).mpr ((gaussPrimaryPrime_dvd_mul hπ hsub).resolve_left hnd)
  rwa [voronoiResidue_eq_self_of_mem hπ_ne ht'_mem, voronoiResidue_eq_self_of_mem hπ_ne (voronoiResidue_mem_voronoiTileFinset hπ_ne t₀)] at heq

private lemma voronoiCoprime_product_equiv {W π : GaussInt} (hW : W ≠ 0) (hπ : isGaussPrimaryPrime π) :
    ∀ a t : GaussInt, GaussCoprime (voronoiResidue (W * π) (a + W * t)) (W * π) ↔ (GaussCoprime a W ∧ ¬ (π ∣ a + W * t)) := fun a t => by
  have hπ_ne := (gaussNormSq_pos_iff π).mp (by linarith [hπ.2.1]); have hWπ := mul_ne_zero hW hπ_ne
  set x := voronoiResidue (W * π) (a + W * t); have hdiff := (voronoiResidue_eq_iff_dvd_sub hWπ).mp (voronoiResidue_self (α := a + W * t) hWπ)
  have hW_diff : W ∣ x - a := by rcases hdiff with ⟨k, hk⟩; exact ⟨π * k + t, by linear_combination hk⟩
  have hπ_diff : π ∣ x - (a + W * t) := dvd_trans (dvd_mul_left π W) hdiff
  have hxW : GaussCoprime x W ↔ GaussCoprime a W := by
    rw [← Decidable.not_iff_not, not_gaussCoprime_iff hW, not_gaussCoprime_iff hW]; refine exists_congr fun q => and_congr_right fun _ => and_congr_left fun hqW => ?_
    rcases dvd_trans hqW hW_diff with ⟨c, hc⟩; exact ⟨fun ⟨k, hk⟩ => ⟨k - c, by linear_combination hk - hc⟩, fun ⟨k, hk⟩ => ⟨k + c, by linear_combination hk + hc⟩⟩
  have hxπ : GaussCoprime x π ↔ ¬ (π ∣ a + W * t) := by
    constructor
    · intro hcop hπa; rcases hπa with ⟨k1, hk1⟩; rcases hπ_diff with ⟨k2, hk2⟩
      have h1 := hcop π ⟨k1 + k2, by linear_combination hk1 + hk2⟩ (dvd_refl π)
      linarith [hπ.2.1]
    · intro hnd; by_contra hnc; rw [not_gaussCoprime_iff hπ_ne] at hnc
      rcases hnc with ⟨q, hq, hqx, hqπ⟩; rw [hπ.2.2 q hq.1 hq.2.1 hqπ] at hqx
      rcases hqx with ⟨k1, hk1⟩; rcases hπ_diff with ⟨k2, hk2⟩
      exact hnd ⟨k1 - k2, by linear_combination hk1 - hk2⟩
  exact ⟨fun hcop => ⟨hxW.mp fun δ h1 h2 => hcop δ h1 (dvd_mul_of_dvd_left h2 π), hxπ.mp fun δ h1 h2 => hcop δ h1 (dvd_mul_of_dvd_right h2 W)⟩, fun ⟨hWc, hπnd⟩ => by
    by_contra hnc; rw [not_gaussCoprime_iff hWπ] at hnc; rcases hnc with ⟨q, hq, hqx, hqWπ⟩
    exact (gaussPrimaryPrime_dvd_mul hq hqWπ).elim (fun hqW => (not_gaussCoprime_iff hW).mpr ⟨q, hq, hqx, hqW⟩ (hxW.mpr hWc)) (fun hqπ => (not_gaussCoprime_iff hπ_ne).mpr ⟨q, hq, hqx, hqπ⟩ (hxπ.mpr hπnd))⟩

theorem gaussTotient_mul_prime {W π : GaussInt} (hW : W ≠ 0) (hπ : isGaussPrimaryPrime π) (hnd : ¬ (π ∣ W)) :
    gaussTotient (W * π) = (gaussNormSq π - 1).toNat * gaussTotient W := by
  have hπ_ne := (gaussNormSq_pos_iff π).mp (by linarith [hπ.2.1]); have hWπ := mul_ne_zero hW hπ_ne
  have hcop_iff := voronoiCoprime_product_equiv hW hπ
  set S_prod := (voronoiUnitFinset W ×ˢ voronoiTileFinset π).filter (fun p => ¬ (π ∣ p.1 + W * p.2))
  have hi : ∀ p ∈ S_prod, voronoiResidue (W * π) (p.1 + W * p.2) ∈ voronoiUnitFinset (W * π) := fun ⟨a, t⟩ hp => by
    simp only [S_prod, Finset.mem_filter, Finset.mem_product, voronoiUnitFinset] at hp ⊢; exact ⟨voronoiResidue_mem_voronoiTileFinset hWπ _, (hcop_iff a t).mpr ⟨hp.1.1.2, hp.2⟩⟩
  have hinj : ∀ p1 ∈ S_prod, ∀ p2 ∈ S_prod, voronoiResidue (W * π) (p1.1 + W * p1.2) = voronoiResidue (W * π) (p2.1 + W * p2.2) → p1 = p2 := by
    rintro ⟨a1, t1⟩ hp1 ⟨a2, t2⟩ hp2 heq; simp only [S_prod, Finset.mem_filter, Finset.mem_product, voronoiUnitFinset] at hp1 hp2; dsimp only at heq
    rcases (voronoiResidue_eq_iff_dvd_sub hWπ).mp heq with ⟨q, hq⟩
    have ha_eq : a1 = a2 := by have := (voronoiResidue_eq_iff_dvd_sub (α := a1) (β := a2) hW).mpr ⟨π * q - (t1 - t2), by linear_combination hq⟩; rwa [voronoiResidue_eq_self_of_mem hW hp1.1.1.1, voronoiResidue_eq_self_of_mem hW hp2.1.1.1] at this
    subst ha_eq; rcases (⟨q, by linear_combination hq⟩ : W * π ∣ W * (t1 - t2)) with ⟨k, hk⟩
    have ht_eq := (voronoiResidue_eq_iff_dvd_sub (α := t1) (β := t2) hπ_ne).mpr ⟨k, mul_left_cancel₀ hW (by linear_combination hk)⟩
    rw [voronoiResidue_eq_self_of_mem hπ_ne hp1.1.2, voronoiResidue_eq_self_of_mem hπ_ne hp2.1.2] at ht_eq; exact Prod.ext rfl ht_eq
  have hsurj : ∀ y ∈ voronoiUnitFinset (W * π), ∃ p, ∃ (_ : p ∈ S_prod), voronoiResidue (W * π) (p.1 + W * p.2) = y := fun y hy => by
    simp only [voronoiUnitFinset, Finset.mem_filter] at hy; set a := voronoiResidue W y; set q := (gaussQRSignature y W).quotient; set t := voronoiResidue π q; set q' := (gaussQRSignature q π).quotient
    have h1' : q * W + a = y := gaussQRSignature_reconstruct hW (α := y); have h2' : q' * π + t = q := gaussQRSignature_reconstruct hπ_ne (α := q)
    have hres_eq : voronoiResidue (W * π) (a + W * t) = y := by rw [← voronoiResidue_eq_self_of_mem hWπ hy.1]; exact (voronoiResidue_eq_iff_dvd_sub hWπ).mpr ⟨-q', by linear_combination h1' + W * h2'⟩
    have hmem_at := (hcop_iff a t).mp (hres_eq.symm ▸ hy.2)
    exact ⟨(a, t), by simp only [S_prod, Finset.mem_filter, Finset.mem_product, voronoiUnitFinset]; exact ⟨⟨⟨voronoiResidue_mem_voronoiTileFinset hW y, hmem_at.1⟩, voronoiResidue_mem_voronoiTileFinset hπ_ne q⟩, hmem_at.2⟩, hres_eq⟩
  unfold gaussTotient; have hcb : S_prod.card = (voronoiUnitFinset (W * π)).card := Finset.card_bij (fun p _ => voronoiResidue (W * π) (p.1 + W * p.2)) hi hinj hsurj; rw [← hcb]
  have hcard_S : S_prod.card = ∑ _a ∈ voronoiUnitFinset W, ((voronoiTileFinset π).card - 1) := by
    rw [show S_prod.card = ∑ a ∈ voronoiUnitFinset W, ((voronoiTileFinset π).filter (fun t => ¬ (π ∣ a + W * t))).card by unfold S_prod; rw [Finset.card_filter, Finset.sum_product]; simp only [Finset.card_filter]]
    refine Finset.sum_congr rfl fun a _ => ?_; obtain ⟨t0, ⟨ht0_m, ht0_d⟩, ht0_u⟩ := gauss_unique_struck_tile hπ hnd a
    have hfilt : (voronoiTileFinset π).filter (fun t => π ∣ a + W * t) = {t0} := by ext t; simp only [Finset.mem_filter, Finset.mem_singleton]; exact ⟨ht0_u t, fun h => h ▸ ⟨ht0_m, ht0_d⟩⟩
    have hsp := Finset.card_filter_add_card_filter_not (s := voronoiTileFinset π) (fun t => π ∣ a + W * t); rw [hfilt, Finset.card_singleton] at hsp; convert Nat.eq_sub_of_add_eq' hsp
  rw [hcard_S, Finset.sum_const, smul_eq_mul, voronoiTileFinset_card hπ_ne, mul_comm]; congr 1
  have h1 : ((gaussNormSq π).toNat : ℤ) = gaussNormSq π := Int.toNat_of_nonneg (by linarith [hπ.2.1])
  exact_mod_cast (by rw [Int.toNat_of_nonneg (by linarith [hπ.2.1]), Int.ofNat_sub (by linarith [hπ.2.1]), h1]; simp : (((gaussNormSq π).toNat - 1 : ℕ) : ℤ) = (((gaussNormSq π - 1).toNat : ℕ) : ℤ))

noncomputable def reduceVoronoiPoly (M : GaussInt) (P : GaussInt →₀ ℤ) : GaussInt →₀ ℤ := P.mapDomain (voronoiResidue M)
noncomputable def voronoiPolyMul (P Q : GaussInt →₀ ℤ) : GaussInt →₀ ℤ := P.sum fun a ca => Q.sum fun b cb => Finsupp.single (a + b) (ca * cb)
noncomputable def voronoiUnitPoly (W : GaussInt) : GaussInt →₀ ℤ := ∑ a ∈ voronoiUnitFinset W, Finsupp.single a 1
noncomputable def voronoiLiftPoly (W π : GaussInt) : GaussInt →₀ ℤ := ∑ t ∈ voronoiTileFinset π, Finsupp.single (W * t) 1
noncomputable def voronoiStrikePoly (W π : GaussInt) : GaussInt →₀ ℤ := ∑ a ∈ voronoiUnitFinset W, ∑ t ∈ (voronoiTileFinset π).filter (fun t => π ∣ a + W * t), Finsupp.single (a + W * t) 1

theorem voronoiPrefixWave_poly_and_totient {W π : GaussInt} (hW : W ≠ 0) (hπ : isGaussPrimaryPrime π) (hnd : ¬ (π ∣ W)) :
    reduceVoronoiPoly (W * π) (voronoiPolyMul (voronoiUnitPoly W) (voronoiLiftPoly W π) - voronoiStrikePoly W π) = voronoiUnitPoly (W * π) ∧
    gaussTotient (W * π) = (gaussNormSq π - 1).toNat * gaussTotient W := by
  have hπ_ne := (gaussNormSq_pos_iff π).mp (by linarith [hπ.2.1]); have hWπ := mul_ne_zero hW hπ_ne
  have hsub_eq : voronoiPolyMul (voronoiUnitPoly W) (voronoiLiftPoly W π) - voronoiStrikePoly W π =
      ∑ a ∈ voronoiUnitFinset W, ∑ t ∈ (voronoiTileFinset π).filter (fun t => ¬ (π ∣ a + W * t)), Finsupp.single (a + W * t) 1 := by
    have hmul_sum : ∀ (s : Finset GaussInt) (Q : GaussInt →₀ ℤ), voronoiPolyMul (∑ a ∈ s, Finsupp.single a 1) Q = ∑ a ∈ s, Q.sum fun b cb => Finsupp.single (a + b) cb := fun s Q => by
      induction s using Finset.induction_on with
      | empty => simp [voronoiPolyMul]
      | insert x s' hxs ih =>
        rw [Finset.sum_insert hxs, Finset.sum_insert hxs, ← ih]; unfold voronoiPolyMul
        rw [Finsupp.sum_add_index (fun _ => by simp) (fun a _ c1 c2 => by
          have hs : ∀ b cb, Finsupp.single (a + b) ((c1 + c2) * cb) = Finsupp.single (a + b) (c1 * cb) + Finsupp.single (a + b) (c2 * cb) := fun b cb => by
            rw [add_mul, Finsupp.single_add]
          simp_rw [hs, Finsupp.sum_add]), Finsupp.sum_single_index (by simp)]; simp only [one_mul]
    have hmul_right : ∀ (a : GaussInt) (s : Finset GaussInt), (∑ t ∈ s, Finsupp.single (W * t) (1 : ℤ)).sum (fun b cb => Finsupp.single (a + b) cb) =
        ∑ t ∈ s, Finsupp.single (a + W * t) (1 : ℤ) := fun a s => by
      induction s using Finset.induction_on with
      | empty => simp
      | insert t s' hts ih =>
        rw [Finset.sum_insert hts, Finset.sum_insert hts, ← ih, Finsupp.sum_add_index (fun _ => by simp) (fun _ _ c1 c2 => by rw [Finsupp.single_add]),
          Finsupp.sum_single_index (by simp)]
    have hmul : voronoiPolyMul (voronoiUnitPoly W) (voronoiLiftPoly W π) = ∑ a ∈ voronoiUnitFinset W, ∑ t ∈ voronoiTileFinset π, Finsupp.single (a + W * t) 1 := by
      unfold voronoiUnitPoly voronoiLiftPoly; rw [hmul_sum]; exact Finset.sum_congr rfl fun a _ => hmul_right a _
    rw [hmul]; unfold voronoiStrikePoly; rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun a _ => sub_eq_of_eq_add ?_
    have hp := Finset.sum_filter_add_sum_filter_not (voronoiTileFinset π) (fun t => π ∣ a + W * t) (fun t => Finsupp.single (a + W * t) (1 : ℤ))
    rw [add_comm] at hp; exact hp.symm
  have hcop_iff := voronoiCoprime_product_equiv hW hπ
  set S_prod := (voronoiUnitFinset W ×ˢ voronoiTileFinset π).filter (fun p => ¬ (π ∣ p.1 + W * p.2))
  have hi : ∀ p ∈ S_prod, voronoiResidue (W * π) (p.1 + W * p.2) ∈ voronoiUnitFinset (W * π) := fun ⟨a, t⟩ hp => by
    simp only [S_prod, Finset.mem_filter, Finset.mem_product, voronoiUnitFinset] at hp ⊢; exact ⟨voronoiResidue_mem_voronoiTileFinset hWπ _, (hcop_iff a t).mpr ⟨hp.1.1.2, hp.2⟩⟩
  have hinj : ∀ p1 ∈ S_prod, ∀ p2 ∈ S_prod, voronoiResidue (W * π) (p1.1 + W * p1.2) = voronoiResidue (W * π) (p2.1 + W * p2.2) → p1 = p2 := by
    rintro ⟨a1, t1⟩ hp1 ⟨a2, t2⟩ hp2 heq; simp only [S_prod, Finset.mem_filter, Finset.mem_product, voronoiUnitFinset] at hp1 hp2; dsimp only at heq
    rcases (voronoiResidue_eq_iff_dvd_sub hWπ).mp heq with ⟨q, hq⟩
    have ha_eq : a1 = a2 := by have := (voronoiResidue_eq_iff_dvd_sub (α := a1) (β := a2) hW).mpr ⟨π * q - (t1 - t2), by linear_combination hq⟩; rwa [voronoiResidue_eq_self_of_mem hW hp1.1.1.1, voronoiResidue_eq_self_of_mem hW hp2.1.1.1] at this
    subst ha_eq; rcases (⟨q, by linear_combination hq⟩ : W * π ∣ W * (t1 - t2)) with ⟨k, hk⟩
    have ht_eq := (voronoiResidue_eq_iff_dvd_sub (α := t1) (β := t2) hπ_ne).mpr ⟨k, mul_left_cancel₀ hW (by linear_combination hk)⟩
    rw [voronoiResidue_eq_self_of_mem hπ_ne hp1.1.2, voronoiResidue_eq_self_of_mem hπ_ne hp2.1.2] at ht_eq; exact Prod.ext rfl ht_eq
  have hsurj : ∀ y ∈ voronoiUnitFinset (W * π), ∃ p, ∃ (_ : p ∈ S_prod), voronoiResidue (W * π) (p.1 + W * p.2) = y := fun y hy => by
    simp only [voronoiUnitFinset, Finset.mem_filter] at hy; set a := voronoiResidue W y; set q := (gaussQRSignature y W).quotient; set t := voronoiResidue π q; set q' := (gaussQRSignature q π).quotient
    have h1' : q * W + a = y := gaussQRSignature_reconstruct hW (α := y); have h2' : q' * π + t = q := gaussQRSignature_reconstruct hπ_ne (α := q)
    have hres_eq : voronoiResidue (W * π) (a + W * t) = y := by rw [← voronoiResidue_eq_self_of_mem hWπ hy.1]; exact (voronoiResidue_eq_iff_dvd_sub hWπ).mpr ⟨-q', by linear_combination h1' + W * h2'⟩
    have hmem_at := (hcop_iff a t).mp (hres_eq.symm ▸ hy.2)
    exact ⟨(a, t), by simp only [S_prod, Finset.mem_filter, Finset.mem_product, voronoiUnitFinset]; exact ⟨⟨⟨voronoiResidue_mem_voronoiTileFinset hW y, hmem_at.1⟩, voronoiResidue_mem_voronoiTileFinset hπ_ne q⟩, hmem_at.2⟩, hres_eq⟩
  have hmap_sum : ∀ (s : Finset GaussInt) (g : GaussInt → GaussInt →₀ ℤ), (∑ x ∈ s, g x).mapDomain (voronoiResidue (W * π)) = ∑ x ∈ s, (g x).mapDomain (voronoiResidue (W * π)) := fun s g => by
    induction s using Finset.induction_on with | empty => simp [Finsupp.mapDomain_zero] | insert x s' hxs ih => rw [Finset.sum_insert hxs, Finset.sum_insert hxs, Finsupp.mapDomain_add, ih]
  refine ⟨?_, gaussTotient_mul_prime hW hπ hnd⟩
  rw [hsub_eq]; unfold reduceVoronoiPoly voronoiUnitPoly; rw [hmap_sum]; simp_rw [hmap_sum, Finsupp.mapDomain_single]
  have hflat : ∑ a ∈ voronoiUnitFinset W, ∑ t ∈ (voronoiTileFinset π).filter (fun t => ¬ (π ∣ a + W * t)), Finsupp.single (voronoiResidue (W * π) (a + W * t)) (1 : ℤ) =
      ∑ p ∈ S_prod, Finsupp.single (voronoiResidue (W * π) (p.1 + W * p.2)) (1 : ℤ) := by
    simp_rw [Finset.sum_filter (s := voronoiTileFinset π)]; rw [← Finset.sum_product']
    exact (Finset.sum_filter (fun p : GaussInt × GaussInt => ¬ (π ∣ p.1 + W * p.2)) (fun p => Finsupp.single (voronoiResidue (W * π) (p.1 + W * p.2)) (1 : ℤ))).symm
  have hcoe : ∀ {α : Type} [DecidableEq α] (s : Finset α) (g : α → GaussInt →₀ ℤ) (y : GaussInt), (∑ x ∈ s, g x) y = ∑ x ∈ s, g x y := fun s g y => by
    induction s using Finset.induction_on with | empty => simp | insert x s' hx _ => simp [Finset.sum_insert hx]
  rw [hflat]; refine Finsupp.ext fun y => ?_; rw [hcoe, hcoe]; simp only [Finsupp.single_apply]
  by_cases hy : y ∈ voronoiUnitFinset (W * π)
  · obtain ⟨p0, hp0, rfl⟩ := hsurj y hy
    rw [Finset.sum_eq_single p0 (fun p hp hne => ite_eq_right fun heq => hne (hinj p hp p0 hp0 heq)) (fun h => absurd hp0 h),
      Finset.sum_eq_single (voronoiResidue (W * π) (p0.1 + W * p0.2)) (fun a _ hne => ite_eq_right fun heq => hne heq) (fun h => absurd hy h)]
  · rw [Finset.sum_eq_zero (fun p hp => by split_ifs with heq <;> [exact absurd (heq ▸ hi p hp) hy; rfl]),
      Finset.sum_eq_zero (fun a ha => by split_ifs with heq <;> [exact absurd (heq ▸ ha) hy; rfl])]
theorem ig_gen_guard_1_overhang_witness : (⟨0, -1⟩ : GaussInt) ∈ voronoiTileFinset ⟨1, 1⟩ ∧ (⟨-1, 0⟩ : GaussInt) ∈ voronoiTileFinset ⟨1, 2⟩ ∧ (gaussQRSignature ((⟨0, -1⟩ : GaussInt) + ⟨1, 1⟩ * ⟨-1, 0⟩) ⟨-1, 3⟩).quotient ≠ 0 := by
  have hr1 : voronoiResidue ⟨1, 1⟩ ⟨0, -1⟩ = ⟨0, -1⟩ := by rfl
  have hr2 : voronoiResidue ⟨1, 2⟩ ⟨-1, 0⟩ = ⟨-1, 0⟩ := by rfl
  have hq : (gaussQRSignature ((⟨0, -1⟩ : GaussInt) + ⟨1, 1⟩ * ⟨-1, 0⟩) ⟨-1, 3⟩).quotient = ⟨0, 1⟩ := by rfl
  refine ⟨hr1 ▸ voronoiResidue_mem_voronoiTileFinset (fun h0 => by have := congrArg GaussInt.re h0; norm_num at this) ⟨0, -1⟩, hr2 ▸ voronoiResidue_mem_voronoiTileFinset (fun h0 => by have := congrArg GaussInt.re h0; norm_num at this) ⟨-1, 0⟩, ?_⟩
  rw [hq]; intro h0; have := congrArg GaussInt.im h0; norm_num at this
-- SECTION 5: PURE-DISCRETE `(1, v - 1, -v)` PRIME-STEP LOCAL-ORDER LAW

def gaussStepList (v : ℤ) : List GaussInt → List (GaussInt × ℤ)
  | [] => [(1, 1)]
  | π :: rest => (gaussStepList v rest).flatMap (fun (d, w) => [(d, w), (d * π, w * (v - 1)), (d * (π * π), w * (-v))])

def gaussLocalOrderSum (v : ℤ) (ps : List GaussInt) (α : GaussInt) : ℤ :=
  (gaussStepList v ps).foldl (fun acc p => acc + p.2 * bPulseGauss p.1 α) 0

private lemma foldl_weighted_add_init (f : GaussInt → ℤ) (l : List (GaussInt × ℤ)) (init : ℤ) :
    l.foldl (fun acc p => acc + p.2 * f p.1) init = init + l.foldl (fun acc p => acc + p.2 * f p.1) 0 := by
  induction l generalizing init with
  | nil => dsimp only [List.foldl_nil]; ring
  | cons dw rest ih => simp only [List.foldl_cons, zero_add]; rw [ih (init + dw.2 * f dw.1), ih (dw.2 * f dw.1)]; ring

private lemma gaussStepList_coprime_props (v : ℤ) : ∀ rest : List GaussInt, (∀ q ∈ rest, isGaussPrimaryPrime q) →
    ∀ dw ∈ gaussStepList v rest, dw.1 ≠ 0 ∧ ∀ π : GaussInt, isGaussPrimaryPrime π → π ∉ rest → ¬ (π ∣ dw.1) := by
  intro rest hrest dw hdw; induction rest generalizing dw with
  | nil =>
    simp only [gaussStepList, List.mem_singleton] at hdw; subst hdw
    refine ⟨(fun h0 => by cases (congrArg GaussInt.re h0)), fun π hπ _ ⟨k, hk⟩ => ?_⟩
    have h1 := congrArg gaussNormSq hk; rw [gaussNormSq_mul, show gaussNormSq 1 = 1 by rfl] at h1
    have hdvd := Int.le_of_dvd (Int.ofNat_lt.mpr (Nat.succ_pos 0)) ⟨gaussNormSq k, h1⟩
    have h2 : (2 : ℤ) ≤ 1 := Int.le_trans hπ.2.1 hdvd
    cases h2
  | cons q rest' ih =>
    simp only [gaussStepList, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hdw
    rcases hdw with ⟨dw', hdw', h_eq⟩; have hq := hrest q List.mem_cons_self
    have hq_ne := (gaussNormSq_pos_iff q).mp (Int.lt_of_lt_of_le (Int.ofNat_lt.mpr (Nat.succ_pos 1)) hq.2.1)
    obtain ⟨hd'0, hd'cop⟩ := ih (fun r hr => hrest r (List.mem_cons_of_mem q hr)) dw' hdw'; rcases h_eq with h1 | h1 | h1
    · rw [h1]; exact ⟨hd'0, fun π hπ hnm => hd'cop π hπ (fun h => hnm (List.mem_cons_of_mem q h))⟩
    · rw [h1]; exact ⟨mul_ne_zero hd'0 hq_ne, fun π hπ hnm hdvd => (gaussPrimaryPrime_dvd_mul hπ hdvd).elim (hd'cop π hπ (fun h => hnm (List.mem_cons_of_mem q h))) (fun h => hnm ((hq.2.2 π hπ.1 hπ.2.1 h) ▸ List.mem_cons_self))⟩
    · rw [h1]; refine ⟨mul_ne_zero hd'0 (mul_ne_zero hq_ne hq_ne), fun π hπ hnm hdvd => ?_⟩
      rcases gaussPrimaryPrime_dvd_mul hπ hdvd with h1 | h2; · exact hd'cop π hπ (fun h => hnm (List.mem_cons_of_mem q h)) h1
      rcases gaussPrimaryPrime_dvd_mul hπ h2 with h3 | h3 <;> exact hnm ((hq.2.2 π hπ.1 hπ.2.1 h3) ▸ List.mem_cons_self)

private lemma gauss_mul_left_cancel {a b c : GaussInt} (ha : a ≠ 0) (h : a * b = a * c) : b = c := by
  have hns : gaussNormSq a * gaussNormSq (b - c) = 0 := by
    rw [← gaussNormSq_mul, mul_sub, h, sub_self, (gaussNormSq_eq_zero_iff 0).mpr rfl]
  have hbc0 := (gaussNormSq_eq_zero_iff _).mp ((Int.mul_eq_zero.mp hns).resolve_left (Int.ne_of_gt ((gaussNormSq_pos_iff _).mpr ha)))
  ext <;> [exact Int.sub_eq_zero.mp (congrArg GaussInt.re hbc0); exact Int.sub_eq_zero.mp (congrArg GaussInt.im hbc0)]

private lemma bPulseGauss_mul_prime_of_not_dvd {d π α : GaussInt} (hd : d ≠ 0) (hπ : isGaussPrimaryPrime π) (hnd : ¬ (π ∣ d)) :
    bPulseGauss (d * π) α = bPulseGauss d α * bPulseGauss π α ∧ bPulseGauss (d * (π * π)) α = bPulseGauss d α * bPulseGauss (π * π) α := by
  have hπ_ne := (gaussNormSq_pos_iff π).mp (Int.lt_of_lt_of_le (Int.ofNat_lt.mpr (Nat.succ_pos 1)) hπ.2.1)
  have hmul : ∀ u : GaussInt, u ≠ 0 → (d * u ∣ α ↔ d ∣ α ∧ u ∣ α) → bPulseGauss (d * u) α = bPulseGauss d α * bPulseGauss u α := fun u hu hiff => by
    have hdu := mul_ne_zero hd hu
    rcases bPulseGauss_eq_zero_or_one hd (α := α) with hd0 | hd1 <;> rcases bPulseGauss_eq_zero_or_one hu (α := α) with hu0 | hu1
    · rw [hd0, hu0, mul_zero, bPulseGauss_eq_zero_iff_not_dvd hdu]; exact fun h => (bPulseGauss_eq_zero_iff_not_dvd hd).mp hd0 (hiff.mp h).1
    · rw [hd0, hu1, zero_mul, bPulseGauss_eq_zero_iff_not_dvd hdu]; exact fun h => (bPulseGauss_eq_zero_iff_not_dvd hd).mp hd0 (hiff.mp h).1
    · rw [hd1, hu0, mul_zero, bPulseGauss_eq_zero_iff_not_dvd hdu]; exact fun h => (bPulseGauss_eq_zero_iff_not_dvd hu).mp hu0 (hiff.mp h).2
    · rw [hd1, hu1, mul_one, bPulseGauss_eq_one_iff_dvd hdu]; exact hiff.mpr ⟨(bPulseGauss_eq_one_iff_dvd hd).mp hd1, (bPulseGauss_eq_one_iff_dvd hu).mp hu1⟩
  refine ⟨hmul π hπ_ne ⟨fun h => ⟨dvd_trans (dvd_mul_right d π) h, dvd_trans (dvd_mul_left π d) h⟩,
    fun ⟨⟨q1, hq1⟩, hπα⟩ => by rcases (gaussPrimaryPrime_dvd_mul hπ (hq1 ▸ hπα)).resolve_left hnd with ⟨q2, hq2⟩; exact ⟨q2, by rw [hq1, hq2]; ring⟩⟩,
    hmul (π * π) (mul_ne_zero hπ_ne hπ_ne) ⟨fun h => ⟨dvd_trans (dvd_mul_right d _) h, dvd_trans (dvd_mul_left _ d) h⟩, fun ⟨⟨q1, hq1⟩, ⟨q2, hq2⟩⟩ => by
      rcases (gaussPrimaryPrime_dvd_mul hπ ⟨π * q2, by rw [← hq1, hq2]; ring⟩).resolve_left hnd with ⟨r1, hr1⟩
      have hπα2 : π ∣ d * r1 := ⟨q2, gauss_mul_left_cancel hπ_ne (by rw [mul_left_comm, ← hr1, ← hq1, hq2]; ring)⟩
      rcases (gaussPrimaryPrime_dvd_mul hπ hπα2).resolve_left hnd with ⟨r2, hr2⟩; exact ⟨r2, by rw [hq1, hr1, hr2]; ring⟩⟩⟩

theorem gaussLocalOrderSum_eq_spec (v : ℤ) {ps : List GaussInt} (hpw : ps.Pairwise (· ≠ ·)) (hpr : ∀ π ∈ ps, isGaussPrimaryPrime π) (α : GaussInt) :
    gaussLocalOrderSum v ps α = if ∃ π ∈ ps, π * π ∣ α then 0 else v ^ (ps.map (fun π => if bPulseGauss π α = 1 then 1 else 0)).sum := by
  have hflat : ∀ π (l : List (GaussInt × ℤ)), (∀ dw ∈ l, bPulseGauss (dw.1 * π) α = bPulseGauss dw.1 α * bPulseGauss π α ∧ bPulseGauss (dw.1 * (π * π)) α = bPulseGauss dw.1 α * bPulseGauss (π * π) α) →
      (l.flatMap (fun (d, w) => [(d, w), (d * π, w * (v - 1)), (d * (π * π), w * (-v))])).foldl (fun acc p => acc + p.2 * bPulseGauss p.1 α) 0 =
        (1 + (v - 1) * bPulseGauss π α + (-v) * bPulseGauss (π * π) α) * l.foldl (fun acc p => acc + p.2 * bPulseGauss p.1 α) 0 := fun π l hfac => by
    induction l with | nil => rw [List.flatMap_nil, List.foldl_nil]; ring | cons dw rest ih =>
      have hdw := hfac dw List.mem_cons_self; have ihr := ih (fun x hx => hfac x (List.mem_cons_of_mem dw hx))
      rw [List.flatMap_cons, List.foldl_append, foldl_weighted_add_init (fun d => bPulseGauss d α), ihr]
      simp only [List.foldl_cons, List.foldl_nil, zero_add]; rw [foldl_weighted_add_init (fun d => bPulseGauss d α) rest (dw.2 * bPulseGauss dw.1 α), hdw.1, hdw.2]; ring
  induction ps with
  | nil =>
    unfold gaussLocalOrderSum gaussStepList
    rw [List.foldl_cons, List.foldl_nil, zero_add, one_mul,
      (bPulseGauss_eq_one_iff_dvd (fun h => by cases (congrArg GaussInt.re h))).mpr ⟨α, (one_mul α).symm⟩,
      ite_eq_right (fun ⟨_, h, _⟩ => by cases h), List.map_nil, List.sum_nil, pow_zero]
  | cons π rest ih =>
    rw [List.pairwise_cons] at hpw; have hπ := hpr π List.mem_cons_self; have hπ_ne := (gaussNormSq_pos_iff π).mp (Int.lt_of_lt_of_le (Int.ofNat_lt.mpr (Nat.succ_pos 1)) hπ.2.1); have hrest_pr := fun q hq => hpr q (List.mem_cons_of_mem π hq)
    rw [show gaussLocalOrderSum v (π :: rest) α = (1 + (v - 1) * bPulseGauss π α + (-v) * bPulseGauss (π * π) α) * gaussLocalOrderSum v rest α from
      hflat π (gaussStepList v rest) fun dw hdw => by obtain ⟨hd0, hcop⟩ := gaussStepList_coprime_props v rest hrest_pr dw hdw; exact bPulseGauss_mul_prime_of_not_dvd hd0 hπ (hcop π hπ (fun hm => hpw.1 π hm rfl)), ih hpw.2 hrest_pr]
    by_cases hsq : π * π ∣ α
    · rw [ite_eq_left (⟨π, List.mem_cons_self, hsq⟩ : ∃ q ∈ π :: rest, q * q ∣ α), (bPulseGauss_eq_one_iff_dvd hπ_ne).mpr (dvd_trans (dvd_mul_left π π) hsq), (bPulseGauss_eq_one_iff_dvd (mul_ne_zero hπ_ne hπ_ne)).mpr hsq]; ring
    · have hbp2 := (bPulseGauss_eq_zero_iff_not_dvd (mul_ne_zero hπ_ne hπ_ne)).mpr hsq
      by_cases hex_rest : ∃ q ∈ rest, q * q ∣ α
      · rcases hex_rest with ⟨q, hq, hqd⟩; rw [ite_eq_left ⟨q, hq, hqd⟩, ite_eq_left ⟨q, List.mem_cons_of_mem π hq, hqd⟩, mul_zero]
      · have hex_not : ¬ ∃ q ∈ π :: rest, q * q ∣ α := fun ⟨q, hm, hqd⟩ => (List.mem_cons.mp hm).elim (fun h => hsq (h ▸ hqd)) (fun h => hex_rest ⟨q, h, hqd⟩)
        rw [ite_eq_right hex_rest, ite_eq_right hex_not]; simp only [List.map_cons, List.sum_cons]
        by_cases hdvd : π ∣ α
        · rw [(bPulseGauss_eq_one_iff_dvd hπ_ne).mpr hdvd, ite_eq_left rfl, hbp2, pow_add, pow_one]; ring
        · rw [(bPulseGauss_eq_zero_iff_not_dvd hπ_ne).mpr hdvd, ite_eq_right (fun h => by cases h), hbp2, zero_add]; ring
def gaussSquarefreeStepList : List GaussInt → List (GaussInt × ℤ)
  | [] => [(1, 1)]
  | π :: rest => (gaussSquarefreeStepList rest).flatMap (fun (d, w) => [(d, w), (d * π, -w)])
def gaussSquareOnlyStepList : List GaussInt → List (GaussInt × ℤ)
  | [] => [(1, 1)]
  | π :: rest => (gaussSquareOnlyStepList rest).flatMap (fun (d, w) => [(d, w), (d * (π * π), -w)])
theorem gaussLocalOrder_special_values (ps : List GaussInt) (hpw : ps.Pairwise (· ≠ ·)) (hpr : ∀ π ∈ ps, isGaussPrimaryPrime π) (α : GaussInt) :
    (gaussLocalOrderSum 0 ps α = if ∀ π ∈ ps, ¬ (π ∣ α) then 1 else 0) ∧ (gaussLocalOrderSum 1 ps α = if ∃ π ∈ ps, π * π ∣ α then 0 else 1) ∧
    (gaussLocalOrderSum (-1) ps α = if ∃ π ∈ ps, π * π ∣ α then 0 else (-1 : ℤ) ^ (ps.map (fun π => if bPulseGauss π α = 1 then 1 else 0)).sum) ∧
    gaussLocalOrderSum 0 ps α = (gaussSquarefreeStepList ps).foldl (fun acc p => acc + p.2 * bPulseGauss p.1 α) 0 ∧
    gaussLocalOrderSum 1 ps α = (gaussSquareOnlyStepList ps).foldl (fun acc p => acc + p.2 * bPulseGauss p.1 α) 0 := by
  have hfl : ∀ (g : (GaussInt × ℤ) → List (GaussInt × ℤ)) (F f : GaussInt → ℤ) (l : List (GaussInt × ℤ)),
      (∀ dw, (g dw).foldl (fun acc p => acc + p.2 * f p.1) 0 = dw.2 * F dw.1) →
      (l.flatMap g).foldl (fun acc p => acc + p.2 * f p.1) 0 = l.foldl (fun acc p => acc + p.2 * F p.1) 0 := fun g F f l hg => by
    induction l with | nil => rfl | cons dw rest ihr =>
      rw [List.flatMap_cons, List.foldl_append, foldl_weighted_add_init f, ihr, hg dw]; simp only [List.foldl_cons, zero_add]; rw [foldl_weighted_add_init F rest (dw.2 * F dw.1)]
  have hcol : ∀ (g1 g2 : (GaussInt × ℤ) → List (GaussInt × ℤ)) (l1 l2 : List (GaussInt × ℤ)) (F f : GaussInt → ℤ),
      (∀ dw, (g1 dw).foldl (fun acc p => acc + p.2 * f p.1) 0 = dw.2 * F dw.1) → (∀ dw, (g2 dw).foldl (fun acc p => acc + p.2 * f p.1) 0 = dw.2 * F dw.1) →
      l1.foldl (fun acc p => acc + p.2 * F p.1) 0 = l2.foldl (fun acc p => acc + p.2 * F p.1) 0 →
      (l1.flatMap g1).foldl (fun acc p => acc + p.2 * f p.1) 0 = (l2.flatMap g2).foldl (fun acc p => acc + p.2 * f p.1) 0 :=
    fun g1 g2 l1 l2 F f hg1 hg2 hl => by rw [hfl g1 F f l1 hg1, hfl g2 F f l2 hg2, hl]
  have h0_eq : ∀ (l : List GaussInt) (f : GaussInt → ℤ), (gaussStepList 0 l).foldl (fun acc p => acc + p.2 * f p.1) 0 = (gaussSquarefreeStepList l).foldl (fun acc p => acc + p.2 * f p.1) 0 := fun l => by
    induction l with | nil => intro f; rfl | cons π rest ih => intro f; exact hcol _ _ _ _ (fun d => f d - f (d * π)) f (fun dw => by simp only [List.foldl_cons, List.foldl_nil, zero_add]; ring) (fun dw => by simp only [List.foldl_cons, List.foldl_nil, zero_add]; ring) (ih (fun d => f d - f (d * π)))
  have h1_eq : ∀ (l : List GaussInt) (f : GaussInt → ℤ), (gaussStepList 1 l).foldl (fun acc p => acc + p.2 * f p.1) 0 = (gaussSquareOnlyStepList l).foldl (fun acc p => acc + p.2 * f p.1) 0 := fun l => by
    induction l with | nil => intro f; rfl | cons π rest ih => intro f; exact hcol _ _ _ _ (fun d => f d - f (d * (π * π))) f (fun dw => by simp only [List.foldl_cons, List.foldl_nil, zero_add]; ring) (fun dw => by simp only [List.foldl_cons, List.foldl_nil, zero_add]; ring) (ih (fun d => f d - f (d * (π * π))))
  refine ⟨?_, ?_, gaussLocalOrderSum_eq_spec (-1) hpw hpr α, h0_eq ps (fun d => bPulseGauss d α), h1_eq ps (fun d => bPulseGauss d α)⟩
  · rw [gaussLocalOrderSum_eq_spec 0 hpw hpr α]; by_cases hsf : ∃ π ∈ ps, π * π ∣ α
    · rcases hsf with ⟨π, hπ, hsq⟩; rw [ite_eq_left ⟨π, hπ, hsq⟩, ite_eq_right fun h => h π hπ (dvd_trans (dvd_mul_left π π) hsq)]
    · rw [ite_eq_right hsf]; by_cases hall : ∀ π ∈ ps, ¬ (π ∣ α)
      · rw [ite_eq_left hall]; have hsum0 : (ps.map (fun π => if bPulseGauss π α = 1 then 1 else 0)).sum = 0 := by
          rw [List.sum_eq_zero_iff]; intro k hk; rcases List.mem_map.mp hk with ⟨π, hπ, rfl⟩; rw [ite_eq_right fun h1 => hall π hπ ((bPulseGauss_eq_one_iff_dvd ((gaussNormSq_pos_iff π).mp (Int.lt_of_lt_of_le (Int.ofNat_lt.mpr (Nat.succ_pos 1)) (hpr π hπ).2.1))).mp h1)]
        rw [hsum0, pow_zero]
      · rw [ite_eq_right hall]
        have hex : ∃ π ∈ ps, π ∣ α := if h : ∃ π ∈ ps, π ∣ α then h else False.elim (hall fun π hπ hd => h ⟨π, hπ, hd⟩)
        rcases hex with ⟨π, hπ, hdvd⟩
        have hmem : 1 ∈ ps.map (fun q => if bPulseGauss q α = 1 then 1 else 0) := List.mem_map.mpr ⟨π, hπ, ite_eq_left ((bPulseGauss_eq_one_iff_dvd ((gaussNormSq_pos_iff π).mp (Int.lt_of_lt_of_le (Int.ofNat_lt.mpr (Nat.succ_pos 1)) (hpr π hπ).2.1))).mpr hdvd)⟩
        exact zero_pow (Nat.ne_of_gt (Nat.pos_of_ne_zero fun h0 => by have := List.sum_eq_zero_iff.mp h0 1 hmem; cases this))
  · rw [gaussLocalOrderSum_eq_spec 1 hpw hpr α]; split_ifs <;> [rfl; exact one_pow _]
theorem gaussLocalOrder_1p2i_vs_2pi_witness :
    gaussLocalOrderSum 0 [⟨1, 2⟩] ⟨1, 2⟩ = 0 ∧ gaussLocalOrderSum 0 [⟨1, 2⟩] ⟨2, 1⟩ = 1 ∧ gaussLocalOrderSum (-1) [⟨1, 2⟩] ⟨1, 2⟩ = -1 ∧ gaussLocalOrderSum (-1) [⟨1, 2⟩] ⟨2, 1⟩ = 1 :=
  ⟨rfl, rfl, rfl, rfl⟩
theorem bPulseGauss_conj_symm (π α : GaussInt) : bPulseGauss (gaussConj π) (gaussConj α) = bPulseGauss π α := by
  have hns : gaussNormSq (gaussConj π) = gaussNormSq π := by unfold gaussNormSq gaussConj; ring
  have hmul : gaussConj α * gaussConj (gaussConj π) = gaussConj (α * gaussConj π) := by rw [gaussConj_involutive, gaussConj_mul, gaussConj_involutive]
  by_cases hπ : π = 0; · subst hπ; unfold bPulseGauss bPulseℤ gaussNormSq gaussConj; simp
  have hn := (gaussNormSq_pos_iff π).mpr hπ; have heq_neg : ∀ m : ℤ, bPulseℤ (gaussNormSq π) (-m) = bPulseℤ (gaussNormSq π) m := fun m => by
    rcases bPulseℤ_eq_zero_or_one hn (m := m) with h0 | h1
    · rw [h0, bPulseℤ_eq_zero_iff_not_dvd hn, Int.dvd_neg]; exact (bPulseℤ_eq_zero_iff_not_dvd hn).mp h0
    · rw [h1, bPulseℤ_eq_one_iff_dvd hn, Int.dvd_neg]; exact (bPulseℤ_eq_one_iff_dvd hn).mp h1
  unfold bPulseGauss; rw [hns, hmul]; simp only [gaussConj, heq_neg]
theorem gaussLocalOrderSum_conj_symm (v : ℤ) (ps : List GaussInt) (α : GaussInt) :
    gaussLocalOrderSum v (ps.map gaussConj) (gaussConj α) = gaussLocalOrderSum v ps α := by
  have hmap : gaussStepList v (ps.map gaussConj) = (gaussStepList v ps).map (fun p => (gaussConj p.1, p.2)) := by
    induction ps with
    | nil => simp [gaussStepList, gaussConj]; ext <;> rfl
    | cons π rest ih => simp only [List.map_cons, gaussStepList, ih, List.flatMap_map, List.map_flatMap]; congr 1; funext ⟨d, w⟩; simp [gaussConj_mul]
  unfold gaussLocalOrderSum; rw [hmap, List.foldl_map]; congr 1; funext acc ⟨d, w⟩; rw [bPulseGauss_conj_symm]
end
end ExactFlickerTheorem.RiemannHypothesis.Research.ImaginaryPrimePulseGeneratorBridge
