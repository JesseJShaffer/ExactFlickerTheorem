module

public import Goldbach.Research.PairedContinuation.ProjRatCayleyEscapeBridge
public import Topologies.Domains.SignedIntegerDomains
public import Goldbach.Research.PairedContinuation.OMCPureRatchetCore
public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.NumberTheory.Wilson
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.FieldSimp

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.ComplexOMCAndRational3DInversionBridge

@[expose] public section

open scoped BigOperators
open ExactFlickerTheorem.Topologies.Domains.SignedIntegerDomains (GaussInt gaussI gaussConj gaussNormSq gaussConj_involutive gaussConj_mul gaussNormSq_mul gauss_mul_re gauss_mul_im)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.ProjRatCayleyEscapeBridge (ProjRat projNorm_mod_ne_zero_of_mod4_eq_three)

/-! # 2D Complex OMC (`ℤ[i]`), Cayley `X^k` Harmonics & `Route 3D-C` Rational 3D Inversion (`LAW-4`/`LAW-5` clean) -/
-- Section 1: 2D Complex OMC on `ℤ[i]` (`GaussInt`)
def toGauss (α : ℤ × ℤ) : GaussInt := ⟨α.1, α.2⟩
def normSq2D (α : ℤ × ℤ) : ℕ := α.1.natAbs ^ 2 + α.2.natAbs ^ 2
def inQ1 (α : ℤ × ℤ) : Prop := 0 < α.1 ∧ 0 ≤ α.2
instance instDecidableInQ1 (α : ℤ × ℤ) : Decidable (inQ1 α) := decidable_of_iff (0 < α.1 ∧ 0 ≤ α.2) Iff.rfl
def IsGaussPrime2D (α : ℤ × ℤ) : Prop :=
  (α.1 = 0 ∧ α.2.natAbs % 4 = 3 ∧ Nat.Prime α.2.natAbs) ∨
  (α.2 = 0 ∧ α.1.natAbs % 4 = 3 ∧ Nat.Prime α.1.natAbs) ∨
  (α.1 ≠ 0 ∧ α.2 ≠ 0 ∧ Nat.Prime (normSq2D α))
instance instDecidableIsGaussPrime2D (α : ℤ × ℤ) : Decidable (IsGaussPrime2D α) :=
  decidable_of_iff ((α.1 = 0 ∧ α.2.natAbs % 4 = 3 ∧ Nat.Prime α.2.natAbs) ∨
    (α.2 = 0 ∧ α.1.natAbs % 4 = 3 ∧ Nat.Prime α.1.natAbs) ∨
    (α.1 ≠ 0 ∧ α.2 ≠ 0 ∧ Nat.Prime (normSq2D α))) Iff.rfl
def gaussLexLT2D (α β : ℤ × ℤ) : Prop :=
  normSq2D α < normSq2D β ∨ (normSq2D α = normSq2D β ∧ (α.1 < β.1 ∨ (α.1 = β.1 ∧ α.2 < β.2)))
def gaussLexLE2D (α β : ℤ × ℤ) : Prop := gaussLexLT2D α β ∨ α = β
instance instDecidableGaussLexLT2D (α β : ℤ × ℤ) : Decidable (gaussLexLT2D α β) :=
  decidable_of_iff (normSq2D α < normSq2D β ∨
    (normSq2D α = normSq2D β ∧ (α.1 < β.1 ∨ (α.1 = β.1 ∧ α.2 < β.2)))) Iff.rfl
instance instDecidableGaussLexLE2D (α β : ℤ × ℤ) : Decidable (gaussLexLE2D α β) :=
  decidable_of_iff (gaussLexLT2D α β ∨ α = β) Iff.rfl
private lemma int_natAbs_sq_coe (x : ℤ) : ((x.natAbs : ℤ) ^ 2) = x * x := by
  rcases Int.le_total 0 x with h | h
  · rw [Int.natAbs_of_nonneg h]; ring
  · rw [Int.ofNat_natAbs_of_nonpos h]; ring
private lemma normSq2D_coe (α : ℤ × ℤ) : (normSq2D α : ℤ) = gaussNormSq (toGauss α) := by
  unfold normSq2D gaussNormSq toGauss
  rw [Int.natCast_add, Int.natCast_pow, Int.natCast_pow, int_natAbs_sq_coe, int_natAbs_sq_coe]
private lemma gaussNormSq_nonneg_2d (z : GaussInt) : 0 ≤ gaussNormSq z := by unfold gaussNormSq; nlinarith
private lemma gaussNormSq_eq_zero_iff_2d (z : GaussInt) : gaussNormSq z = 0 ↔ z = 0 := by
  refine ⟨fun h => ?_, fun h => by subst h; simp [gaussNormSq]⟩
  unfold gaussNormSq at h; have hr : z.re = 0 := (by nlinarith); have hi : z.im = 0 := (by nlinarith)
  ext <;> simp [hr, hi]
private lemma gaussNormSq_pos_iff_2d (z : GaussInt) : 0 < gaussNormSq z ↔ z ≠ 0 :=
  ⟨fun h hz => by subst hz; simp [gaussNormSq] at h,
   fun h => lt_of_le_of_ne (gaussNormSq_nonneg_2d z) (fun h0 => h ((gaussNormSq_eq_zero_iff_2d z).mp h0.symm))⟩
private lemma gauss_mul_conj_eq (z : GaussInt) : z * gaussConj z = ⟨gaussNormSq z, 0⟩ := by
  ext <;> simp [gaussConj, gaussNormSq]; ring
private lemma gaussNormSq_conj_2d (z : GaussInt) : gaussNormSq (gaussConj z) = gaussNormSq z := by
  unfold gaussNormSq gaussConj; dsimp only; ring

lemma gaussDvd_iff_check (δ α : GaussInt) :
    δ ∣ α ↔ if δ = 0 then α = 0
      else (α * gaussConj δ).re % gaussNormSq δ = 0 ∧ (α * gaussConj δ).im % gaussNormSq δ = 0 := by
  by_cases h0 : δ = 0
  · subst h0; simp [zero_dvd_iff]
  · simp only [h0, ↓reduceIte]; have hN : 0 < gaussNormSq δ := (gaussNormSq_pos_iff_2d δ).mpr h0
    refine ⟨fun ⟨γ, hγ⟩ => ?_, fun ⟨hr0, hi0⟩ => ?_⟩
    · have hmul : α * gaussConj δ = ⟨gaussNormSq δ * γ.re, gaussNormSq δ * γ.im⟩ := by
        calc α * gaussConj δ = (δ * gaussConj δ) * γ := by rw [hγ]; ring
          _ = ⟨gaussNormSq δ * γ.re, gaussNormSq δ * γ.im⟩ := by rw [gauss_mul_conj_eq]; ext <;> simp
      rw [hmul]; exact ⟨Int.mul_emod_right _ _, Int.mul_emod_right _ _⟩
    · set N := gaussNormSq δ; set q₁ := (α * gaussConj δ).re / N; set q₂ := (α * gaussConj δ).im / N
      have hq₁ : N * q₁ = (α * gaussConj δ).re := (by linarith [Int.mul_ediv_add_emod (α * gaussConj δ).re N])
      have hq₂ : N * q₂ = (α * gaussConj δ).im := (by linarith [Int.mul_ediv_add_emod (α * gaussConj δ).im N])
      refine ⟨⟨q₁, q₂⟩, sub_eq_zero.mp ((gaussNormSq_eq_zero_iff_2d _).mp ((Int.mul_eq_zero.mp ?_).resolve_right (ne_of_gt hN)))⟩
      have heq : (α - δ * ⟨q₁, q₂⟩) * gaussConj δ = 0 := by
        have h1 : α * gaussConj δ = ⟨N, 0⟩ * ⟨q₁, q₂⟩ := (by ext <;> simp [hq₁, hq₂])
        calc (α - δ * ⟨q₁, q₂⟩) * gaussConj δ = α * gaussConj δ - (δ * gaussConj δ) * ⟨q₁, q₂⟩ := by ring
          _ = 0 := by rw [h1, gauss_mul_conj_eq, sub_self]
      have hns : gaussNormSq (α - δ * ⟨q₁, q₂⟩) * N = 0 := by
        rw [show N = gaussNormSq (gaussConj δ) from (gaussNormSq_conj_2d δ).symm, ← gaussNormSq_mul, heq]
        simp [gaussNormSq]
      exact hns

instance instDecidableDvdGaussInt (δ α : GaussInt) : Decidable (δ ∣ α) :=
  decidable_of_iff (if δ = 0 then α = 0 else (α * gaussConj δ).re % gaussNormSq δ = 0 ∧
    (α * gaussConj δ).im % gaussNormSq δ = 0) (gaussDvd_iff_check δ α).symm
def primaryBox2D (M : ℕ) : Finset (ℤ × ℤ) := Finset.Icc (1 : ℤ) (M : ℤ) ×ˢ Finset.Icc (0 : ℤ) (M : ℤ)
def IsGaussLPF2D (π β : ℤ × ℤ) : Prop :=
  β ≠ (0, 0) ∧ inQ1 π ∧ IsGaussPrime2D π ∧ toGauss π ∣ toGauss β ∧
  ∀ q : ℤ × ℤ, inQ1 q → IsGaussPrime2D q → toGauss q ∣ toGauss β → gaussLexLE2D π q
private lemma gaussNormSq_dvd_of_dvd_2d {a b : GaussInt} (h : a ∣ b) : gaussNormSq a ∣ gaussNormSq b := by
  rcases h with ⟨c, rfl⟩; exact ⟨gaussNormSq c, gaussNormSq_mul a c⟩
private lemma gaussNormSq_le_of_dvd_2d {a b : GaussInt} (hb : b ≠ 0) (h : a ∣ b) :
    gaussNormSq a ≤ gaussNormSq b := by
  rcases h with ⟨c, rfl⟩
  have hc1 : 1 ≤ gaussNormSq c := Int.add_one_le_of_lt ((gaussNormSq_pos_iff_2d c).mpr (fun h0 => hb (by rw [h0, mul_zero])))
  rw [gaussNormSq_mul]; nlinarith [gaussNormSq_nonneg_2d a]
private lemma mem_primaryBox2D_of_dvd {q β : ℤ × ℤ} (hβ : β ≠ (0, 0)) (hq1 : inQ1 q)
    (hd : toGauss q ∣ toGauss β) : q ∈ primaryBox2D (normSq2D β) := by
  have hle := gaussNormSq_le_of_dvd_2d (fun h0 => hβ (Prod.ext (congrArg GaussInt.re h0) (congrArg GaussInt.im h0))) hd
  rw [← normSq2D_coe β] at hle; have h1 : 1 ≤ q.1 := Int.add_one_le_of_lt hq1.1
  have hq_sq : q.1 * q.1 + q.2 * q.2 ≤ (normSq2D β : ℤ) := hle
  have hre_le : q.1 ≤ (normSq2D β : ℤ) := (by nlinarith [mul_self_nonneg q.2])
  have him_le : q.2 ≤ (normSq2D β : ℤ) := by
    rcases eq_or_lt_of_le hq1.2 with him0 | himp
    · rw [← him0]; exact Int.natCast_nonneg _
    · have := Int.add_one_le_of_lt himp; nlinarith [mul_self_nonneg q.1]
  exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨h1, hre_le⟩, Finset.mem_Icc.mpr ⟨hq1.2, him_le⟩⟩
lemma isGaussLPF2D_iff_bounded (π β : ℤ × ℤ) :
    IsGaussLPF2D π β ↔ (β ≠ (0, 0) ∧ inQ1 π ∧ IsGaussPrime2D π ∧ toGauss π ∣ toGauss β ∧
     ∀ q ∈ primaryBox2D (normSq2D β), inQ1 q → IsGaussPrime2D q → toGauss q ∣ toGauss β → gaussLexLE2D π q) :=
  ⟨fun ⟨hβ, hq1, hpr, hd, hmin⟩ => ⟨hβ, hq1, hpr, hd, fun q _ => hmin q⟩,
   fun ⟨hβ, hq1, hpr, hd, hmin⟩ => ⟨hβ, hq1, hpr, hd, fun q hqq1 hqpr hqd => hmin q (mem_primaryBox2D_of_dvd hβ hqq1 hqd) hqq1 hqpr hqd⟩⟩
instance instDecidableIsGaussLPF2D (π β : ℤ × ℤ) : Decidable (IsGaussLPF2D π β) :=
  decidable_of_iff (β ≠ (0, 0) ∧ inQ1 π ∧ IsGaussPrime2D π ∧ toGauss π ∣ toGauss β ∧
    ∀ q ∈ primaryBox2D (normSq2D β), inQ1 q → IsGaussPrime2D q → toGauss q ∣ toGauss β → gaussLexLE2D π q)
    (isGaussLPF2D_iff_bounded π β).symm
private lemma gaussLexLT2D_trans {a b c : ℤ × ℤ} (hab : gaussLexLT2D a b) (hbc : gaussLexLT2D b c) : gaussLexLT2D a c := by
  rcases hab with h1 | ⟨hn1, h1⟩ <;> rcases hbc with h2 | ⟨hn2, h2⟩
  · exact Or.inl (lt_trans h1 h2)
  · exact Or.inl (hn2 ▸ h1)
  · exact Or.inl (hn1.symm ▸ h2)
  · right; refine ⟨hn1.trans hn2, ?_⟩; rcases h1 with ha1 | ⟨ha1, ha2⟩ <;> rcases h2 with hb1 | ⟨hb1, hb2⟩
    · exact Or.inl (lt_trans ha1 hb1)
    · exact Or.inl (hb1 ▸ ha1)
    · exact Or.inl (ha1.symm ▸ hb1)
    · exact Or.inr ⟨ha1.trans hb1, lt_trans ha2 hb2⟩
private lemma gaussLexLE2D_antisymm {a b : ℤ × ℤ} (hab : gaussLexLE2D a b) (hba : gaussLexLE2D b a) : a = b := by
  rcases hab with h1 | rfl
  · rcases hba with h2 | h2
    · exact False.elim (by rcases gaussLexLT2D_trans h1 h2 with h | ⟨_, h | ⟨_, h⟩⟩ <;> exact lt_irrefl _ h)
    · exact h2.symm
  · rfl
private lemma gaussLexLE2D_trans {a b c : ℤ × ℤ} (hab : gaussLexLE2D a b) (hbc : gaussLexLE2D b c) : gaussLexLE2D a c :=
  hab.elim (fun h1 => hbc.elim (fun h2 => Or.inl (gaussLexLT2D_trans h1 h2)) (fun h => h ▸ Or.inl h1)) (fun h => h ▸ hbc)

private lemma gaussLexLE2D_total (a b : ℤ × ℤ) : gaussLexLE2D a b ∨ gaussLexLE2D b a := by
  rcases lt_trichotomy (normSq2D a) (normSq2D b) with hn | hn | hn
  · exact Or.inl (Or.inl (Or.inl hn))
  · rcases lt_trichotomy a.1 b.1 with hr | hr | hr
    · exact Or.inl (Or.inl (Or.inr ⟨hn, Or.inl hr⟩))
    · rcases lt_trichotomy a.2 b.2 with hi | hi | hi
      · exact Or.inl (Or.inl (Or.inr ⟨hn, Or.inr ⟨hr, hi⟩⟩))
      · exact Or.inl (Or.inr (Prod.ext hr hi))
      · exact Or.inr (Or.inl (Or.inr ⟨hn.symm, Or.inr ⟨hr.symm, hi⟩⟩))
    · exact Or.inr (Or.inl (Or.inr ⟨hn.symm, Or.inl hr⟩))
  · exact Or.inr (Or.inl (Or.inl hn))

theorem isGaussLPF2D_unique {π₁ π₂ β : ℤ × ℤ} (h₁ : IsGaussLPF2D π₁ β) (h₂ : IsGaussLPF2D π₂ β) : π₁ = π₂ :=
  gaussLexLE2D_antisymm (h₁.2.2.2.2 π₂ h₂.2.1 h₂.2.2.1 h₂.2.2.2.1) (h₂.2.2.2.2 π₁ h₁.2.1 h₁.2.2.1 h₁.2.2.2.1)

private def gaussPrimaryUnit2D (z : GaussInt) : GaussInt :=
  if 0 < z.re ∧ 0 ≤ z.im then 1 else if z.re ≤ 0 ∧ 0 < z.im then gaussI
  else if z.re < 0 ∧ z.im ≤ 0 then -1 else -gaussI

private def gaussPrimaryPart2D (z : GaussInt) : GaussInt := gaussConj (gaussPrimaryUnit2D z) * z

private lemma gaussPrimaryDecompose2D {z : GaussInt} (hz : z ≠ 0) :
    gaussNormSq (gaussPrimaryUnit2D z) = 1 ∧ inQ1 ((gaussPrimaryPart2D z).re, (gaussPrimaryPart2D z).im) ∧
    gaussPrimaryUnit2D z * gaussPrimaryPart2D z = z := by
  have hunit : ∀ u : GaussInt, u = 1 ∨ u = gaussI ∨ u = -1 ∨ u = -gaussI → gaussNormSq u = 1 ∧ u * gaussConj u = 1 :=
    fun u hu => by rcases hu with rfl | rfl | rfl | rfl <;> exact ⟨by simp [gaussNormSq, gaussI], by ext <;> simp [gaussConj, gaussI]⟩
  unfold gaussPrimaryPart2D gaussPrimaryUnit2D inQ1; split_ifs with h1 h2 h3
  · obtain ⟨hn, hm⟩ := hunit 1 (Or.inl rfl); exact ⟨hn, by simpa [gaussConj] using h1, by rw [← mul_assoc, hm, one_mul]⟩
  · obtain ⟨hn, hm⟩ := hunit gaussI (Or.inr (Or.inl rfl))
    exact ⟨hn, ⟨by simp only [gaussConj, gaussI, gauss_mul_re]; linarith [h2.2], by simp only [gaussConj, gaussI, gauss_mul_im]; linarith [h2.1]⟩,
      by rw [← mul_assoc, hm, one_mul]⟩
  · obtain ⟨hn, hm⟩ := hunit (-1) (Or.inr (Or.inr (Or.inl rfl)))
    have hr : (gaussConj (-1) * z).re = -z.re := (by simp [gaussConj]); have hi : (gaussConj (-1) * z).im = -z.im := (by simp [gaussConj])
    exact ⟨hn, ⟨by linarith [h3.1], by linarith [h3.2]⟩, by rw [← mul_assoc, hm, one_mul]⟩
  · obtain ⟨hn, hm⟩ := hunit (-gaussI) (Or.inr (Or.inr (Or.inr rfl)))
    have hre_nn : 0 ≤ z.re := by
      by_contra hlt; have hlt' : z.re < 0 := lt_of_not_ge hlt
      by_cases him : 0 < z.im; exact h2 ⟨le_of_lt hlt', him⟩; exact h3 ⟨hlt', le_of_not_gt him⟩
    have him_neg : z.im < 0 := by
      by_contra hge; have him0 : 0 ≤ z.im := le_of_not_gt hge
      by_cases hre0 : z.re = 0
      · by_cases him0' : z.im = 0; exact hz (by ext <;> assumption); exact h2 ⟨le_of_eq hre0, lt_of_le_of_ne him0 (fun h => him0' h.symm)⟩
      · exact h1 ⟨lt_of_le_of_ne hre_nn (fun h => hre0 h.symm), him0⟩
    have hr : (gaussConj (-gaussI) * z).re = -z.im := (by simp [gaussConj, gaussI])
    have hi : (gaussConj (-gaussI) * z).im = z.re := (by simp [gaussConj, gaussI])
    exact ⟨hn, ⟨by linarith, by linarith⟩, by rw [← mul_assoc, hm, one_mul]⟩

private lemma gaussNormSq_eq_one_cases {u : GaussInt} (hu : gaussNormSq u = 1) : u = 1 ∨ u = -1 ∨ u = gaussI ∨ u = -gaussI := by
  unfold gaussNormSq at hu; have hle : -1 ≤ u.re ∧ u.re ≤ 1 := (by constructor <;> nlinarith)
  by_cases hm1 : u.re = -1
  · have hi : u.im = 0 := (by nlinarith); right; left; ext <;> simp [hm1, hi]
  · by_cases h0 : u.re = 0
    · rcases mul_self_eq_one_iff.mp (by nlinarith : u.im * u.im = 1) with hi | hi
      · right; right; left; ext <;> simp [gaussI, h0, hi]
      · right; right; right; ext <;> simp [gaussI, h0, hi]
    · have hr : u.re = 1 := le_antisymm hle.2 (Int.add_one_le_of_lt (lt_of_le_of_ne (by
        rcases lt_or_eq_of_le hle.1 with h | h; exact Int.add_one_le_of_lt h; exact absurd h.symm hm1) (fun h => h0 h.symm)))
      have hi : u.im = 0 := (by nlinarith); left; ext <;> simp [hr, hi]

private lemma gaussUnit_eq_one_of_Q1 {u x y : GaussInt} (hx : inQ1 (x.re, x.im)) (hy : inQ1 (y.re, y.im))
    (hu : gaussNormSq u = 1) (heq : x = u * y) : u = 1 := by
  rcases gaussNormSq_eq_one_cases hu with rfl | rfl | rfl | rfl
  · rfl
  · exfalso; have h := congrArg GaussInt.re heq; simp at h; linarith [hx.1, hy.1]
  · exfalso; have h := congrArg GaussInt.re heq; simp [gaussI] at h; linarith [hx.1, hy.2]
  · exfalso; have h := congrArg GaussInt.im heq; simp [gaussI] at h; linarith [hx.2, hy.1]

private def roundDivZ (a N : ℤ) : ℤ := if 2 * (a % N) ≤ N then a / N else a / N + 1

private lemma gaussQR2D_exists (α π : GaussInt) (hπ : π ≠ 0) : ∃ q r : GaussInt, α = q * π + r ∧ gaussNormSq r < gaussNormSq π := by
  have hbd : ∀ a : ℤ, 4 * (a - roundDivZ a (gaussNormSq π) * gaussNormSq π) ^ 2 ≤ gaussNormSq π ^ 2 := fun a => by
    unfold roundDivZ; have hN := (gaussNormSq_pos_iff_2d π).mpr hπ; have hdm := Int.mul_ediv_add_emod a (gaussNormSq π)
    have h0 := Int.emod_nonneg a (ne_of_gt hN); have hlt := Int.emod_lt_of_pos a hN; split_ifs with h
    · rw [show a - (a / gaussNormSq π) * gaussNormSq π = a % gaussNormSq π by linarith]; nlinarith
    · have hgt : gaussNormSq π < 2 * (a % gaussNormSq π) := lt_of_not_ge h
      rw [show a - (a / gaussNormSq π + 1) * gaussNormSq π = a % gaussNormSq π - gaussNormSq π by linarith]; nlinarith
  set N := gaussNormSq π; have hN : 0 < N := (gaussNormSq_pos_iff_2d π).mpr hπ
  set p := α * gaussConj π; set q : GaussInt := ⟨roundDivZ p.re N, roundDivZ p.im N⟩; set r : GaussInt := α - q * π
  refine ⟨q, r, by ring, ?_⟩
  have hr_mul : r * gaussConj π = ⟨p.re - q.re * N, p.im - q.im * N⟩ := by
    calc r * gaussConj π = p - q * (π * gaussConj π) := by ring
      _ = ⟨p.re - q.re * N, p.im - q.im * N⟩ := by
          rw [gauss_mul_conj_eq, show gaussNormSq π = N from rfl]
          ext <;> simp [gauss_mul_re, gauss_mul_im, q]
  have hns : gaussNormSq r * N = (p.re - q.re * N) ^ 2 + (p.im - q.im * N) ^ 2 := by
    have := congrArg gaussNormSq hr_mul; rw [gaussNormSq_mul, gaussNormSq_conj_2d] at this; rw [this]; unfold gaussNormSq; dsimp only; ring
  have h2 : 2 * gaussNormSq r ≤ N := (by nlinarith [hbd p.re, hbd p.im]); nlinarith [gaussNormSq_nonneg_2d r]

private lemma gauss_bezout_aux : ∀ (n : ℕ) (x y : GaussInt), (gaussNormSq y).toNat = n →
    ∃ g u v : GaussInt, g ∣ x ∧ g ∣ y ∧ g = u * x + v * y := by
  intro n; induction n using Nat.strong_induction_on with | ind n ih =>
    intro x y hn; by_cases hy : y = 0
    · subst hy; exact ⟨x, 1, 0, dvd_refl x, dvd_zero x, by ring⟩
    · obtain ⟨q, r, hrec, hlt⟩ := gaussQR2D_exists x y hy
      have hlt_nat : (gaussNormSq r).toNat < n := by
        rw [← hn, ← Int.ofNat_lt, Int.toNat_of_nonneg (gaussNormSq_nonneg_2d r),
            Int.toNat_of_nonneg (le_of_lt ((gaussNormSq_pos_iff_2d y).mpr hy))]; exact hlt
      obtain ⟨g, u', v', hgy, hgr, hlin⟩ := ih _ hlt_nat y r rfl
      exact ⟨g, v', u' - v' * q, hrec ▸ dvd_add (dvd_mul_of_dvd_right hgy q) hgr, hgy, by rw [hlin, show r = x - q * y by rw [hrec]; ring]; ring⟩

private def IsQ1Irred2D (π : GaussInt) : Prop :=
  inQ1 (π.re, π.im) ∧ 2 ≤ gaussNormSq π ∧ ∀ δ : GaussInt, inQ1 (δ.re, δ.im) → 2 ≤ gaussNormSq δ → gaussNormSq δ < gaussNormSq π → ¬ (δ ∣ π)

private lemma gauss_euclid_q1_irred {π a b : GaussInt} (hπ : IsQ1Irred2D π) (hdvd : π ∣ a * b) : π ∣ a ∨ π ∣ b := by
  by_cases ha : π ∣ a
  · exact Or.inl ha
  right; obtain ⟨g, u, v, hgπ, hga, hlin⟩ := gauss_bezout_aux _ π a rfl
  have hπ0 : π ≠ 0 := (gaussNormSq_pos_iff_2d π).mp (by linarith [hπ.2.1])
  obtain ⟨hug, hg₁Q, hgdec⟩ := gaussPrimaryDecompose2D (fun h0 => hπ0 (zero_dvd_iff.mp (h0 ▸ hgπ)))
  set ug := gaussPrimaryUnit2D g; set g₁ := gaussPrimaryPart2D g
  have hg₁_dvd_π : g₁ ∣ π := dvd_trans ⟨ug, by rw [← hgdec, mul_comm]⟩ hgπ
  have hg₁_dvd_a : g₁ ∣ a := dvd_trans ⟨ug, by rw [← hgdec, mul_comm]⟩ hga
  rcases eq_or_lt_of_le (Int.add_one_le_of_lt (by unfold gaussNormSq; nlinarith [hg₁Q.1] : 0 < gaussNormSq g₁)) with hg₁_1 | hg₁_gt
  · have hg₁_eq : g₁ = 1 := by
      unfold gaussNormSq at hg₁_1; have hre1 : 1 ≤ g₁.re := Int.add_one_le_of_lt hg₁Q.1
      have him0 : g₁.im = 0 := (by nlinarith [hg₁Q.2]); have hre_eq : g₁.re = 1 := (by nlinarith); ext <;> simp [hre_eq, him0]
    have hgc : g * gaussConj g = 1 := (by rw [gauss_mul_conj_eq, show gaussNormSq g = 1 by rw [← hgdec, gaussNormSq_mul, hug, hg₁_eq]; simp [gaussNormSq]]; rfl)
    have hb1 : b = ((u * gaussConj g) * b) * π + (v * gaussConj g) * (a * b) := by
      calc b = (g * gaussConj g) * b := by rw [hgc, one_mul]
        _ = ((u * π + v * a) * gaussConj g) * b := by rw [hlin]
        _ = _ := by ring
    rw [hb1]; exact dvd_add (dvd_mul_left π _) (dvd_mul_of_dvd_right hdvd _)
  · rcases eq_or_lt_of_le (gaussNormSq_le_of_dvd_2d hπ0 hg₁_dvd_π) with heq | hlt
    · rcases hg₁_dvd_π with ⟨γ, hγ⟩; have hmul : gaussNormSq π = gaussNormSq g₁ * gaussNormSq γ := (by rw [hγ, gaussNormSq_mul])
      have hγ1 : gaussNormSq γ = 1 := (by nlinarith [hπ.2.1]); have hcomm : π = γ * g₁ := (by rw [hγ, mul_comm])
      exact absurd ((by rw [hcomm, gaussUnit_eq_one_of_Q1 hπ.1 hg₁Q hγ1 hcomm, one_mul] : π = g₁) ▸ hg₁_dvd_a) ha
    · exact False.elim (hπ.2.2 g₁ hg₁Q (Int.add_one_le_of_lt hg₁_gt) hlt hg₁_dvd_π)

private lemma exists_q1_irred_dvd_aux : ∀ (n : ℕ) (z : GaussInt), (gaussNormSq z).toNat = n →
    2 ≤ gaussNormSq z → ∃ π : GaussInt, IsQ1Irred2D π ∧ π ∣ z := by
  intro n; induction n using Nat.strong_induction_on with | ind n ih =>
    intro z hn hz2; have hz0 : z ≠ 0 := (gaussNormSq_pos_iff_2d z).mp (by linarith)
    obtain ⟨hu, hz₁Q, hzdec⟩ := gaussPrimaryDecompose2D hz0
    set u := gaussPrimaryUnit2D z; set z₁ := gaussPrimaryPart2D z
    have hz₁_ns : gaussNormSq z₁ = gaussNormSq z := (by have := congrArg gaussNormSq hzdec; rw [gaussNormSq_mul, hu, one_mul] at this; exact this)
    have hz₁_dvd_z : z₁ ∣ z := ⟨u, by rw [← hzdec, mul_comm]⟩
    set S := (primaryBox2D n).filter (fun δ => inQ1 δ ∧ 2 ≤ gaussNormSq (toGauss δ) ∧ gaussNormSq (toGauss δ) < gaussNormSq z₁ ∧ toGauss δ ∣ z₁)
    by_cases h0 : S.card = 0
    · refine ⟨z₁, ⟨hz₁Q, hz₁_ns ▸ hz2, fun δ hδQ hδ2 hlt hdvd => ?_⟩, hz₁_dvd_z⟩
      have hz₁0 : z₁ ≠ 0 := (gaussNormSq_pos_iff_2d z₁).mp (hz₁_ns ▸ by linarith)
      have hbox : (δ.re, δ.im) ∈ primaryBox2D n := by
        have hmem := mem_primaryBox2D_of_dvd (q := (δ.re, δ.im)) (β := (z₁.re, z₁.im))
          (fun h => hz₁0 (by ext; exact congrArg Prod.fst h; exact congrArg Prod.snd h))
          hδQ (by rw [show toGauss (δ.re, δ.im) = δ from rfl, show toGauss (z₁.re, z₁.im) = z₁ from rfl]; exact hdvd)
        have hns_eq : normSq2D (z₁.re, z₁.im) = n := (by rw [← hn, ← hz₁_ns, ← Int.ofNat_inj, normSq2D_coe, Int.toNat_of_nonneg (by linarith)]; rfl)
        rwa [hns_eq] at hmem
      have hmemS : (δ.re, δ.im) ∈ S := Finset.mem_filter.mpr ⟨hbox, hδQ, hδ2, hlt, hdvd⟩
      rw [Finset.card_eq_zero.mp h0] at hmemS; exact Finset.notMem_empty _ hmemS
    · obtain ⟨δ, hδ⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero h0); obtain ⟨_, _, hδ2, hδlt, hδdvd⟩ := Finset.mem_filter.mp hδ
      have hlt_n : (gaussNormSq (toGauss δ)).toNat < n := (by rw [← hn, ← Int.ofNat_lt, Int.toNat_of_nonneg (by linarith), Int.toNat_of_nonneg (by linarith)]; linarith)
      obtain ⟨π, hπ_ir, hπδ⟩ := ih _ hlt_n (toGauss δ) rfl hδ2; exact ⟨π, hπ_ir, dvd_trans hπδ (dvd_trans hδdvd hz₁_dvd_z)⟩

private lemma exists_split_prime_of_mod4_ne_3 {p : ℕ} (hp : Nat.Prime p) (hp4 : p % 4 ≠ 3) :
    ∃ g : GaussInt, inQ1 (g.re, g.im) ∧ gaussNormSq g = (p : ℤ) ∧ g ∣ ⟨(p : ℤ), 0⟩ := by
  have : Fact p.Prime := ⟨hp⟩; set z : ZMod p := ((Nat.factorial ((p - 1) / 2) : ℕ) : ZMod p); set k : ℕ := z.val
  have hklt : k < p := ZMod.val_lt z
  have hkdvd : (p : ℤ) ∣ (k : ℤ) ^ 2 + 1 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
    (by push_cast; rw [ZMod.natCast_zmod_val z, ZMod.half_factorial_sq_eq_neg_one (p := p) hp4]; ring)
  obtain ⟨g, u, v, hgp, hgk, hlin⟩ := gauss_bezout_aux _ ⟨(p : ℤ), 0⟩ ⟨(k : ℤ), 1⟩ rfl; have hgn_nn := gaussNormSq_nonneg_2d g
  have hgn_nat : (gaussNormSq g).toNat ∣ p ^ 2 := by
    rw [← Int.natCast_dvd_natCast]; push_cast; rw [Int.toNat_of_nonneg hgn_nn]; simpa [gaussNormSq, sq] using gaussNormSq_dvd_of_dvd_2d hgp
  obtain ⟨i, hi2, hgi⟩ := (Nat.dvd_prime_pow hp).mp hgn_nat
  have hgiZ : gaussNormSq g = (p : ℤ) ^ i := (by rw [← Int.toNat_of_nonneg hgn_nn, hgi]; push_cast; rfl)
  have hp2z : (2 : ℤ) ≤ (p : ℤ) := (by exact_mod_cast hp.two_le)
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by rcases i with _ | _ | _ | i'; exact Or.inl rfl; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr rfl); exfalso; linarith) with rfl | rfl | rfl
  · exfalso; have hgc : g * gaussConj g = 1 := (by rw [gauss_mul_conj_eq, show gaussNormSq g = 1 by simpa using hgiZ]; rfl)
    have hp_dvd_prod : (⟨(p : ℤ), 0⟩ : GaussInt) ∣ ⟨(k : ℤ), 1⟩ * ⟨(k : ℤ), -1⟩ := by
      rcases hkdvd with ⟨m, hm⟩; rw [show (⟨(k : ℤ), 1⟩ : GaussInt) * ⟨(k : ℤ), -1⟩ = ⟨(k : ℤ) ^ 2 + 1, 0⟩ by ext <;> simp; ring]
      exact ⟨⟨m, 0⟩, by ext <;> simp [hm]⟩
    have hp_dvd_km : (⟨(p : ℤ), 0⟩ : GaussInt) ∣ ⟨(k : ℤ), -1⟩ := by
      have heq : (⟨(k : ℤ), -1⟩ : GaussInt) = ((u * gaussConj g) * ⟨(k : ℤ), -1⟩) * ⟨(p : ℤ), 0⟩ + (v * gaussConj g) * (⟨(k : ℤ), 1⟩ * ⟨(k : ℤ), -1⟩) := by
        calc (⟨(k : ℤ), -1⟩ : GaussInt) = (g * gaussConj g) * ⟨(k : ℤ), -1⟩ := by rw [hgc, one_mul]
          _ = ((u * ⟨(p : ℤ), 0⟩ + v * ⟨(k : ℤ), 1⟩) * gaussConj g) * ⟨(k : ℤ), -1⟩ := by rw [hlin]
          _ = _ := by ring
      rw [heq]; exact dvd_add (dvd_mul_left _ _) (dvd_mul_of_dvd_right hp_dvd_prod _)
    have hns_dvd : (p : ℤ) ^ 2 ∣ (k : ℤ) ^ 2 + 1 := (by simpa [gaussNormSq, sq] using gaussNormSq_dvd_of_dvd_2d hp_dvd_km)
    have hk1 : (k : ℤ) ≤ (p : ℤ) - 1 := by linarith [show (k : ℤ) < (p : ℤ) from Int.ofNat_lt.mpr hklt]
    have hk0 : (0 : ℤ) ≤ (k : ℤ) := Int.natCast_nonneg k
    have hle := Int.le_of_dvd (by nlinarith) hns_dvd; nlinarith
  · have hg_ns : gaussNormSq g = (p : ℤ) := (by simpa using hgiZ)
    obtain ⟨hug, hg₁Q, hgdec⟩ := gaussPrimaryDecompose2D ((gaussNormSq_pos_iff_2d g).mp (by linarith))
    set ug := gaussPrimaryUnit2D g; set g₁ := gaussPrimaryPart2D g
    have hg₁_ns : gaussNormSq g₁ = (p : ℤ) := (by have := congrArg gaussNormSq hgdec; rw [gaussNormSq_mul, hug, one_mul] at this; linarith)
    exact ⟨g₁, hg₁Q, hg₁_ns, dvd_trans ⟨ug, by rw [← hgdec, mul_comm]⟩ hgp⟩
  · exfalso; have hg_ns : gaussNormSq g = (p : ℤ) ^ 2 := (by simpa using hgiZ); rcases hgp with ⟨c, hc⟩
    have hc1 : gaussNormSq c = 1 := by
      have hmul : gaussNormSq ⟨(p : ℤ), 0⟩ = gaussNormSq g * gaussNormSq c := (by rw [hc, gaussNormSq_mul])
      have hpn : gaussNormSq (⟨(p : ℤ), 0⟩ : GaussInt) = (p : ℤ) ^ 2 := (by unfold gaussNormSq; dsimp only; ring)
      nlinarith [show (0 : ℤ) < (p : ℤ) ^ 2 by nlinarith]
    have hp_dvd_g : (⟨(p : ℤ), 0⟩ : GaussInt) ∣ g := ⟨gaussConj c, by
      calc g = g * (c * gaussConj c) := by rw [gauss_mul_conj_eq, hc1]; ext <;> simp
        _ = (g * c) * gaussConj c := by ring
        _ = (⟨(p : ℤ), 0⟩ : GaussInt) * gaussConj c := by rw [← hc]⟩
    rcases dvd_trans hp_dvd_g hgk with ⟨w, hw⟩; have him1 := congrArg GaussInt.im hw; simp only [gauss_mul_im, zero_mul, add_zero] at him1
    have hle := Int.le_of_dvd (by norm_num) ⟨w.im, him1⟩; linarith

private lemma isGaussPrime2D_of_q1_irred {π : GaussInt} (hπ : IsQ1Irred2D π) : IsGaussPrime2D (π.re, π.im) := by
  by_cases him0 : π.im = 0
  · right; left; set p : ℕ := π.re.natAbs; have hp_coe : (p : ℤ) = π.re := Int.natAbs_of_nonneg (le_of_lt hπ.1.1)
    have hπ_eq : π = ⟨(p : ℤ), 0⟩ := (by ext <;> simp [hp_coe, him0])
    have hp2 : 2 ≤ p := (by have : (p : ℤ) * (p : ℤ) = gaussNormSq π := (by unfold gaussNormSq; rw [him0, hp_coe]; ring); nlinarith [hπ.2.1])
    have hprime : Nat.Prime p := by
      rw [Nat.prime_def_lt']; refine ⟨hp2, fun d hd2 hdlt ⟨m, hm⟩ => ?_⟩; have hdz : (2 : ℤ) ≤ (d : ℤ) := (by exact_mod_cast hd2)
      have hd_lt : gaussNormSq ⟨(d : ℤ), 0⟩ < gaussNormSq π := (by unfold gaussNormSq; dsimp only; rw [him0, ← hp_coe]; have : (d : ℤ) < (p : ℤ) := (by exact_mod_cast hdlt); nlinarith)
      exact hπ.2.2 ⟨(d : ℤ), 0⟩ ⟨by linarith, le_refl 0⟩ (by unfold gaussNormSq; dsimp only; nlinarith) hd_lt ⟨⟨(m : ℤ), 0⟩, by ext <;> simp [← hp_coe, hm, him0]⟩
    have hp4 : p % 4 = 3 := by
      by_contra hp4ne; obtain ⟨g, hgQ, hgns, hgdvd⟩ := exists_split_prime_of_mod4_ne_3 hprime hp4ne
      have hp2z : (2 : ℤ) ≤ (p : ℤ) := (by exact_mod_cast hp2)
      exact hπ.2.2 g hgQ (by linarith) (by rw [hgns, hπ_eq]; unfold gaussNormSq; dsimp only; nlinarith) (hπ_eq ▸ hgdvd)
    exact ⟨him0, hp4, hprime⟩
  · right; right; have hre0 : π.re ≠ 0 := ne_of_gt hπ.1.1; refine ⟨hre0, him0, ?_⟩; by_contra hnotp
    set N := normSq2D (π.re, π.im); have hN2 : 2 ≤ N := (by have : (2 : ℤ) ≤ (N : ℤ) := (by rw [normSq2D_coe]; exact hπ.2.1); exact_mod_cast this)
    set p := N.minFac; have hp : Nat.Prime p := Nat.minFac_prime (by linarith)
    have hpsq : p * p ≤ N := (by simpa [pow_two] using Nat.minFac_sq_le_self (lt_of_lt_of_le (by norm_num) hN2) hnotp)
    have hp_lt : p < N := (by have := hp.two_le; nlinarith)
    have hns_eq : gaussNormSq π = (normSq2D (π.re, π.im) : ℤ) := (normSq2D_coe (π.re, π.im)).symm
    have hpdvd_ns : (p : ℤ) ∣ gaussNormSq π := (by rw [hns_eq]; exact_mod_cast Nat.minFac_dvd N)
    have hp2z : (2 : ℤ) ≤ (p : ℤ) := (by exact_mod_cast hp.two_le)
    have hp_lt_z : (p : ℤ) < gaussNormSq π := (by rw [hns_eq]; exact_mod_cast hp_lt)
    by_cases hp4 : p % 4 = 3
    · have hpre : p ∣ π.re.natAbs := by
        by_contra hndvd; have hpos := Int.natAbs_pos.mpr hre0
        apply projNorm_mod_ne_zero_of_mod4_eq_three p π.re.natAbs hpos π.im hp hp4 hndvd
        rw [show (ProjRat.ofFrame π.re.natAbs hpos π.im).projNorm = gaussNormSq π by unfold ProjRat.projNorm ProjRat.ofFrame gaussNormSq; dsimp only; rw [int_natAbs_sq_coe]; ring]; exact hpdvd_ns
      have hpreZ : (p : ℤ) ∣ π.re := Int.natCast_dvd.mpr hpre
      have hpimZ : (p : ℤ) ∣ π.im := Int.natCast_dvd.mpr ((hp.dvd_mul.mp (Int.natCast_dvd_natCast.mp
        (by rw [Int.natCast_mul, ← sq, int_natAbs_sq_coe]; exact (Int.dvd_add_right (dvd_mul_of_dvd_left hpreZ π.re)).mp hpdvd_ns))).elim id id)
      have hp_lt_π : gaussNormSq ⟨(p : ℤ), 0⟩ < gaussNormSq π := by
        unfold gaussNormSq; dsimp only; rcases hpimZ with ⟨b, hb⟩; have hb0 : b ≠ 0 := fun h0 => him0 (by rw [hb, h0, mul_zero])
        have hb1 : 1 ≤ b * b := (lt_or_gt_of_ne hb0).elim
          (fun hlt => by have := Int.le_sub_one_of_lt hlt; nlinarith)
          (fun hgt => by have := Int.add_one_le_of_lt hgt; nlinarith)
        have : (p : ℤ) * (p : ℤ) ≤ π.im * π.im := (by rw [hb]; nlinarith); linarith [mul_pos hπ.1.1 hπ.1.1]
      exact hπ.2.2 ⟨(p : ℤ), 0⟩ ⟨Int.natCast_pos.mpr hp.pos, le_refl 0⟩ (by unfold gaussNormSq; dsimp only; nlinarith) hp_lt_π
        (by rcases hpreZ with ⟨a, ha⟩; rcases hpimZ with ⟨b, hb⟩; exact ⟨⟨a, b⟩, by ext <;> simp [ha, hb]⟩)
    · obtain ⟨g₁, hg₁Q, hg₁_ns, hg₁_dvd_p⟩ := exists_split_prime_of_mod4_ne_3 hp hp4
      have hg₁_ir : IsQ1Irred2D g₁ := ⟨hg₁Q, by linarith, fun δ _ hδ2 hδlt hδdvd => by
        have hδ_nat : (gaussNormSq δ).toNat ∣ p := by
          rw [← Int.natCast_dvd_natCast, Int.toNat_of_nonneg (gaussNormSq_nonneg_2d δ), ← hg₁_ns]
          exact gaussNormSq_dvd_of_dvd_2d hδdvd
        rcases hp.eq_one_or_self_of_dvd _ hδ_nat with h1 | heq
        · have : gaussNormSq δ = 1 := (by rw [← Int.toNat_of_nonneg (gaussNormSq_nonneg_2d δ), h1]; rfl); linarith
        · have : gaussNormSq δ = (p : ℤ) := by rw [← Int.toNat_of_nonneg (gaussNormSq_nonneg_2d δ), heq]
          linarith [hg₁_ns]⟩
      have hp_dvd_prod : (⟨(p : ℤ), 0⟩ : GaussInt) ∣ π * gaussConj π := (by rcases hpdvd_ns with ⟨m, hm⟩; rw [gauss_mul_conj_eq]; exact ⟨⟨m, 0⟩, by ext <;> simp [hm]⟩)
      rcases gauss_euclid_q1_irred hg₁_ir (dvd_trans hg₁_dvd_p hp_dvd_prod) with h1 | h2
      · exact hπ.2.2 g₁ hg₁Q (by linarith) (by linarith) h1
      · have hc_dvd : gaussConj g₁ ∣ π := by rcases h2 with ⟨c, hc⟩; exact ⟨gaussConj c, by rw [← gaussConj_mul, ← hc, gaussConj_involutive]⟩
        obtain ⟨huc, hg₂Q, hgcdec⟩ := gaussPrimaryDecompose2D ((gaussNormSq_pos_iff_2d _).mp (by rw [gaussNormSq_conj_2d]; linarith))
        set uc := gaussPrimaryUnit2D (gaussConj g₁); set g₂ := gaussPrimaryPart2D (gaussConj g₁)
        have hg₂_ns : gaussNormSq g₂ = (p : ℤ) := (by have := congrArg gaussNormSq hgcdec; rw [gaussNormSq_mul, huc, one_mul, gaussNormSq_conj_2d] at this; linarith)
        exact hπ.2.2 g₂ hg₂Q (by linarith) (by linarith) (dvd_trans ⟨uc, by rw [← hgcdec, mul_comm]⟩ hc_dvd)

private lemma finset_exists_gaussLex2D_min (S : Finset (ℤ × ℤ)) (hne : S.Nonempty) : ∃ π ∈ S, ∀ q ∈ S, gaussLexLE2D π q := by
  induction S using Finset.induction_on with
  | empty => exact False.elim (Finset.not_nonempty_empty hne)
  | @insert a s _ ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · exact ⟨a, Finset.mem_singleton_self a, fun q hq => (Finset.mem_singleton.mp hq) ▸ Or.inr rfl⟩
    · obtain ⟨π, hπs, hπm⟩ := ih hs; rcases gaussLexLE2D_total a π with h | h
      · exact ⟨a, Finset.mem_insert_self a s, fun q hq => (Finset.mem_insert.mp hq).elim (· ▸ Or.inr rfl) (fun hqs => gaussLexLE2D_trans h (hπm q hqs))⟩
      · exact ⟨π, Finset.mem_insert_of_mem hπs, fun q hq => (Finset.mem_insert.mp hq).elim (· ▸ h) (hπm q)⟩

theorem exists_isGaussLPF2D {β : ℤ × ℤ} (h2 : 2 ≤ normSq2D β) : ∃ π : ℤ × ℤ, IsGaussLPF2D π β := by
  have hβ : β ≠ (0, 0) := fun h0 => by subst h0; simp [normSq2D] at h2
  obtain ⟨π₀, hπ₀_ir, hπ₀_dvd⟩ := exists_q1_irred_dvd_aux _ (toGauss β) rfl (by rw [← normSq2D_coe]; exact_mod_cast h2)
  set S := (primaryBox2D (normSq2D β)).filter (fun q => inQ1 q ∧ IsGaussPrime2D q ∧ toGauss q ∣ toGauss β)
  obtain ⟨π, hπS, hπmin⟩ := finset_exists_gaussLex2D_min S ⟨_, Finset.mem_filter.mpr
    ⟨mem_primaryBox2D_of_dvd hβ hπ₀_ir.1 hπ₀_dvd, hπ₀_ir.1, isGaussPrime2D_of_q1_irred hπ₀_ir, hπ₀_dvd⟩⟩
  obtain ⟨_, hπQ, hπpr, hπdvd⟩ := Finset.mem_filter.mp hπS
  exact ⟨π, hβ, hπQ, hπpr, hπdvd, fun q hqQ hqpr hqdvd => hπmin q (Finset.mem_filter.mpr ⟨mem_primaryBox2D_of_dvd hβ hqQ hqdvd, hqQ, hqpr, hqdvd⟩)⟩

private lemma card_filter_add_not_2d {α : Type*} [DecidableEq α] (s : Finset α) (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter (fun x => ¬ p x)).card = s.card := by
  have hdisj : Disjoint (s.filter p) (s.filter (fun x => ¬ p x)) :=
    Finset.disjoint_left.mpr fun _ h1 h2 => (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  have hunion : s.filter p ∪ s.filter (fun x => ¬ p x) = s := by
    ext a; simp only [Finset.mem_union, Finset.mem_filter]
    exact ⟨fun h => h.elim And.left And.left, fun ha => if hp : p a then Or.inl ⟨ha, hp⟩ else Or.inr ⟨ha, hp⟩⟩
  rw [← Finset.card_union_of_disjoint hdisj, hunion]

def omcLowerPrimes2D (W_win : Finset (ℤ × ℤ)) : Finset (ℤ × ℤ) := W_win.filter IsGaussPrime2D
def omcUpperPrimes2D (E : ℤ × ℤ) (W_win : Finset (ℤ × ℤ)) : Finset (ℤ × ℤ) := W_win.filter (fun α => IsGaussPrime2D (E.1 - α.1, E.2 - α.2))
def omcWitnessPA2D (E : ℤ × ℤ) (W_win : Finset (ℤ × ℤ)) : Finset (ℤ × ℤ) := W_win.filter (fun α => IsGaussPrime2D α ∧ IsGaussPrime2D (E.1 - α.1, E.2 - α.2))
def omcMissSet2D (E : ℤ × ℤ) (W_win : Finset (ℤ × ℤ)) : Finset (ℤ × ℤ) := W_win.filter (fun α => IsGaussPrime2D α ∧ ¬ IsGaussPrime2D (E.1 - α.1, E.2 - α.2))
def omcCCSet2D (E : ℤ × ℤ) (W_win : Finset (ℤ × ℤ)) : Finset (ℤ × ℤ) := W_win.filter (fun α => ¬ IsGaussPrime2D α ∧ ¬ IsGaussPrime2D (E.1 - α.1, E.2 - α.2))

theorem omc_six_cardinality_conservation_2d (E : ℤ × ℤ) (W_win : Finset (ℤ × ℤ)) :
    (omcLowerPrimes2D W_win).card = (omcWitnessPA2D E W_win).card + (omcMissSet2D E W_win).card ∧
    (omcWitnessPA2D E W_win).card + W_win.card =
      (omcLowerPrimes2D W_win).card + (omcUpperPrimes2D E W_win).card + (omcCCSet2D E W_win).card := by
  have h1 : (omcLowerPrimes2D W_win).card = (omcWitnessPA2D E W_win).card + (omcMissSet2D E W_win).card := by
    have hs := card_filter_add_not_2d (omcLowerPrimes2D W_win) (fun α => IsGaussPrime2D (E.1 - α.1, E.2 - α.2))
    rw [show (omcLowerPrimes2D W_win).filter (fun α => IsGaussPrime2D (E.1 - α.1, E.2 - α.2)) = omcWitnessPA2D E W_win by ext α; simp [omcLowerPrimes2D, omcWitnessPA2D, and_assoc],
        show (omcLowerPrimes2D W_win).filter (fun α => ¬ IsGaussPrime2D (E.1 - α.1, E.2 - α.2)) = omcMissSet2D E W_win by ext α; simp [omcLowerPrimes2D, omcMissSet2D, and_assoc]] at hs; exact hs.symm
  have h2 : (W_win.filter (fun α => ¬ IsGaussPrime2D α)).card =
      (W_win.filter (fun α => ¬ IsGaussPrime2D α ∧ IsGaussPrime2D (E.1 - α.1, E.2 - α.2))).card + (omcCCSet2D E W_win).card := by
    have hs := card_filter_add_not_2d (W_win.filter (fun α => ¬ IsGaussPrime2D α)) (fun α => IsGaussPrime2D (E.1 - α.1, E.2 - α.2))
    rw [show (W_win.filter (fun α => ¬ IsGaussPrime2D α)).filter (fun α => IsGaussPrime2D (E.1 - α.1, E.2 - α.2)) = W_win.filter (fun α => ¬ IsGaussPrime2D α ∧ IsGaussPrime2D (E.1 - α.1, E.2 - α.2)) by ext α; simp [and_assoc],
        show (W_win.filter (fun α => ¬ IsGaussPrime2D α)).filter (fun α => ¬ IsGaussPrime2D (E.1 - α.1, E.2 - α.2)) = omcCCSet2D E W_win by ext α; simp [omcCCSet2D, and_assoc]] at hs; exact hs.symm
  have h3 : (omcUpperPrimes2D E W_win).card = (omcWitnessPA2D E W_win).card + (W_win.filter (fun α => ¬ IsGaussPrime2D α ∧ IsGaussPrime2D (E.1 - α.1, E.2 - α.2))).card := by
    have hs := card_filter_add_not_2d (omcUpperPrimes2D E W_win) IsGaussPrime2D
    rw [show (omcUpperPrimes2D E W_win).filter IsGaussPrime2D = omcWitnessPA2D E W_win by ext α; simp only [omcUpperPrimes2D, omcWitnessPA2D, Finset.mem_filter]; tauto,
        show (omcUpperPrimes2D E W_win).filter (fun α => ¬ IsGaussPrime2D α) = W_win.filter (fun α => ¬ IsGaussPrime2D α ∧ IsGaussPrime2D (E.1 - α.1, E.2 - α.2)) by ext α; simp only [omcUpperPrimes2D, Finset.mem_filter]; tauto] at hs; exact hs.symm
  have htot := card_filter_add_not_2d W_win IsGaussPrime2D
  change (omcLowerPrimes2D W_win).card + (W_win.filter (fun α => ¬ IsGaussPrime2D α)).card = W_win.card at htot
  exact ⟨h1, by linarith⟩

def lpfSlice2D (E : ℤ × ℤ) (W_win : Finset (ℤ × ℤ)) (π : ℤ × ℤ) : Finset (ℤ × ℤ) :=
  (omcMissSet2D E W_win).filter (fun α => IsGaussLPF2D π (E.1 - α.1, E.2 - α.2))

def gaussPrimeBank2D (M : ℕ) : Finset (ℤ × ℤ) := (primaryBox2D M).filter (fun π => inQ1 π ∧ IsGaussPrime2D π)

theorem disjoint_lpf_owner_partition_2d {E : ℤ × ℤ} {W_win : Finset (ℤ × ℤ)} {M : ℕ}
    (hwin : ∀ α ∈ W_win, 2 ≤ normSq2D (E.1 - α.1, E.2 - α.2) ∧ normSq2D (E.1 - α.1, E.2 - α.2) ≤ M) :
    let P_bank := gaussPrimeBank2D M; (P_bank : Set (ℤ × ℤ)).PairwiseDisjoint (lpfSlice2D E W_win) ∧
    (∑ π ∈ P_bank, (lpfSlice2D E W_win π).card) = (omcMissSet2D E W_win).card ∧
    (omcWitnessPA2D E W_win).card + (∑ π ∈ P_bank, (lpfSlice2D E W_win π).card) = (omcLowerPrimes2D W_win).card := by
  intro P_bank
  have hdisj : (P_bank : Set (ℤ × ℤ)).PairwiseDisjoint (lpfSlice2D E W_win) := fun π₁ _ π₂ _ hne =>
    Finset.disjoint_left.mpr fun α h1 h2 => hne (isGaussLPF2D_unique (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2)
  have hbi : P_bank.biUnion (lpfSlice2D E W_win) = omcMissSet2D E W_win := by
    ext α; simp only [Finset.mem_biUnion, lpfSlice2D, Finset.mem_filter]; refine ⟨fun ⟨_, _, hαm, _⟩ => hαm, fun hαm => ?_⟩
    obtain ⟨h2, hleM⟩ := hwin α (Finset.mem_filter.mp hαm).1; obtain ⟨π, hπ⟩ := exists_isGaussLPF2D h2
    obtain ⟨h1, h2'⟩ := Finset.mem_product.mp (mem_primaryBox2D_of_dvd hπ.1 hπ.2.1 hπ.2.2.2.1)
    have hbox : π ∈ primaryBox2D M := Finset.mem_product.mpr
      ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp h1).1, le_trans (Finset.mem_Icc.mp h1).2 (by exact_mod_cast hleM)⟩,
       Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp h2').1, le_trans (Finset.mem_Icc.mp h2').2 (by exact_mod_cast hleM)⟩⟩
    exact ⟨π, Finset.mem_filter.mpr ⟨hbox, hπ.2.1, hπ.2.2.1⟩, hαm, hπ⟩
  have hsum : (∑ π ∈ P_bank, (lpfSlice2D E W_win π).card) = (omcMissSet2D E W_win).card := (by rw [← Finset.card_biUnion hdisj, hbi])
  exact ⟨hdisj, hsum, by linarith [(omc_six_cardinality_conservation_2d E W_win).1]⟩

/-- **`IG-LPF-GUARD-1` (`(1, 2) ≺ (2, 1)` Norm-5 Tie-Breaking on `ℤ[i]`):** -/
theorem ig_lpf_guard1_2d :
    normSq2D (1, 2) = 5 ∧ normSq2D (2, 1) = 5 ∧ IsGaussPrime2D (1, 2) ∧ IsGaussPrime2D (2, 1) ∧
    inQ1 (1, 2) ∧ inQ1 (2, 1) ∧ gaussLexLT2D (1, 2) (2, 1) ∧
    toGauss (1, 2) ∣ toGauss (5, 0) ∧ toGauss (2, 1) ∣ toGauss (5, 0) ∧ IsGaussLPF2D (1, 2) (5, 0) := by
  have hp12 : IsGaussPrime2D (1, 2) := Or.inr (Or.inr ⟨by norm_num, by norm_num, by norm_num [normSq2D]⟩)
  have hp21 : IsGaussPrime2D (2, 1) := Or.inr (Or.inr ⟨by norm_num, by norm_num, by norm_num [normSq2D]⟩)
  have hd12 : toGauss (1, 2) ∣ toGauss (5, 0) := ⟨⟨1, -2⟩, by ext <;> simp [toGauss]⟩
  have hd21 : toGauss (2, 1) ∣ toGauss (5, 0) := ⟨⟨2, -1⟩, by ext <;> simp [toGauss]⟩
  have hlpf : IsGaussLPF2D (1, 2) (5, 0) := by
    refine ⟨by norm_num, ⟨by norm_num, by norm_num⟩, hp12, hd12, fun q hq1 hqpr hqd => ?_⟩
    have h25 : ((5 ^ 2 : ℕ) : ℤ) = gaussNormSq (toGauss (5, 0)) := by simp [gaussNormSq, toGauss]
    have hq_dvd_25 : normSq2D q ∣ 5 ^ 2 := Int.natCast_dvd_natCast.mp (by rw [normSq2D_coe q, h25]; exact gaussNormSq_dvd_of_dvd_2d hqd)
    have hq_eq5 : normSq2D q = 5 := by
      rcases hqpr with ⟨hq10, _, _⟩ | ⟨hq20, hmod3, hpr1⟩ | ⟨_, _, hprn⟩
      · exfalso; linarith [hq1.1]
      · exfalso; have hsq : q.1.natAbs ^ 2 ∣ 5 ^ 2 := by simpa [normSq2D, hq20] using hq_dvd_25
        have hd5 : q.1.natAbs ∣ 5 := hpr1.dvd_of_dvd_pow (dvd_trans (dvd_pow_self _ (by norm_num)) hsq)
        have hq5 : q.1.natAbs = 5 := ((Nat.dvd_prime (by norm_num)).mp hd5).resolve_left hpr1.ne_one
        rw [hq5] at hmod3; norm_num at hmod3
      · exact ((Nat.dvd_prime (by norm_num)).mp (hprn.dvd_of_dvd_pow hq_dvd_25)).resolve_left hprn.ne_one
    rcases eq_or_ne q.1 1 with hq1_1 | hq1_ne
    · have hq2_sq : q.2.natAbs ^ 2 = 4 := (by unfold normSq2D at hq_eq5; rw [hq1_1] at hq_eq5; simp at hq_eq5; linarith)
      have hna2 : q.2.natAbs = 2 := by
        rw [sq] at hq2_sq
        rcases lt_trichotomy q.2.natAbs 2 with hlt | heq | hgt
        · exfalso; have h1 : q.2.natAbs ≤ 1 := Nat.lt_succ_iff.mp hlt; have := Nat.mul_le_mul h1 h1; linarith
        · exact heq
        · exfalso; have := Nat.mul_le_mul hgt hgt; linarith
      have hnaZ : (q.2.natAbs : ℤ) = 2 := by exact_mod_cast hna2
      exact Or.inr (Prod.ext hq1_1.symm (by linarith [Int.natAbs_of_nonneg hq1.2] : (2 : ℤ) = q.2))
    · have hq1_ge2 : 2 ≤ q.1 := lt_of_le_of_ne (Int.add_one_le_of_lt hq1.1) (fun h => hq1_ne h.symm)
      exact Or.inl (Or.inr ⟨by rw [hq_eq5]; norm_num [normSq2D], Or.inl (by linarith)⟩)
  exact ⟨by norm_num [normSq2D], by norm_num [normSq2D], hp12, hp21, ⟨by norm_num, by norm_num⟩,
    ⟨by norm_num, by norm_num⟩, Or.inr ⟨by norm_num [normSq2D], Or.inl (by norm_num)⟩, hd12, hd21, hlpf⟩

theorem not_isGaussPrime2D_realAxis_of_mod4_ne_3 (p : ℕ) (hp4 : p % 4 ≠ 3) : ¬ IsGaussPrime2D ((p : ℤ), 0) := by
  rintro (⟨_, h3, _⟩ | ⟨_, h3, _⟩ | ⟨_, h0, _⟩)
  · simp at h3
  · apply hp4; simpa [Int.natAbs_natCast] using h3
  · exact h0 rfl

/-- **`COMPLEX-OMC-GUARD-1`:** Real-axis splits `(a, 0) + (b, 0) = (4k, 0)` (`k ≥ 1`, `a, b ≥ 2`) fail Gaussian primality. -/
theorem complex_omc_guard1_real_axis_collapse (k : ℕ) (_hk : 1 ≤ k) (a b : ℤ)
    (ha : 2 ≤ a) (hb : 2 ≤ b) (hsum : a + b = 4 * (k : ℤ)) : ¬ (IsGaussPrime2D (a, 0) ∧ IsGaussPrime2D (b, 0)) := by
  rintro ⟨hpa, hpb⟩
  have ha4 : a % 4 = 3 := by
    rcases hpa with ⟨_, _⟩ | ⟨_, ha3, _⟩ | ⟨_, h0, _⟩
    · linarith
    · have h : (a.natAbs : ℤ) % 4 = 3 := (by exact_mod_cast ha3); rwa [Int.natAbs_of_nonneg (by linarith)] at h
    · exact absurd rfl h0
  have hb4 : b % 4 = 3 := by
    rcases hpb with ⟨_, _⟩ | ⟨_, hb3, _⟩ | ⟨_, h0, _⟩
    · linarith
    · have h : (b.natAbs : ℤ) % 4 = 3 := (by exact_mod_cast hb3); rwa [Int.natAbs_of_nonneg (by linarith)] at h
    · exact absurd rfl h0
  have hmod : (a + b) % 4 = 2 := (by rw [Int.add_emod, ha4, hb4]; norm_num)
  have hmod0 : (a + b) % 4 = 0 := (by rw [hsum]; exact Int.mul_emod_right 4 (k : ℤ)); linarith

theorem complex_omc_guard1_real_axis_window_zero (k : ℕ) (hk : 1 ≤ k) (W_win : Finset (ℤ × ℤ))
    (hreal : ∀ α ∈ W_win, α.2 = 0 ∧ 2 ≤ α.1 ∧ 2 ≤ 4 * (k : ℤ) - α.1) :
    omcWitnessPA2D (4 * (k : ℤ), 0) W_win = ∅ ∧ (omcWitnessPA2D (4 * (k : ℤ), 0) W_win).card = 0 := by
  have hempty : omcWitnessPA2D (4 * (k : ℤ), 0) W_win = ∅ := by
    ext α; simp only [omcWitnessPA2D, Finset.mem_filter, Finset.notMem_empty, iff_false]; rintro ⟨hαW, hpa, hpb⟩
    obtain ⟨him, ha2, hb2⟩ := hreal α hαW; have hα_eq : α = (α.1, 0) := Prod.ext rfl him
    have hβ_eq : (4 * (k : ℤ) - α.1, (0 : ℤ) - α.2) = (4 * (k : ℤ) - α.1, 0) := (by simp [him])
    rw [hα_eq] at hpa; rw [hβ_eq] at hpb
    exact complex_omc_guard1_real_axis_collapse k hk α.1 (4 * (k : ℤ) - α.1) ha2 hb2 (by ring) ⟨hpa, hpb⟩
  exact ⟨hempty, by rw [hempty, Finset.card_empty]⟩

/-- Explicit 2D midpoint-centered Gaussian Goldbach witness: `(20, 0) = (10, 3) + (10, -3)`. -/
theorem complex_omc_e20_midpoint_witness :
    ((10 + 10, 3 + (-3)) : ℤ × ℤ) = (20, 0) ∧ normSq2D (10, 3) = 109 ∧ normSq2D (10, -3) = 109 ∧
    Nat.Prime 109 ∧ IsGaussPrime2D (10, 3) ∧ IsGaussPrime2D (10, -3) ∧
    (10, 3) ∈ omcWitnessPA2D (20, 0) {(10, 3)} ∧ 0 < (omcWitnessPA2D (20, 0) {(10, 3)}).card := by
  have hp109 : Nat.Prime 109 := (by norm_num)
  have hp1 : IsGaussPrime2D (10, 3) := Or.inr (Or.inr ⟨by norm_num, by norm_num, by simpa [normSq2D] using hp109⟩)
  have hp2 : IsGaussPrime2D (10, -3) := Or.inr (Or.inr ⟨by norm_num, by norm_num, by simpa [normSq2D] using hp109⟩)
  have hmem : (10, 3) ∈ omcWitnessPA2D (20, 0) {(10, 3)} := Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _, hp1, by simpa using hp2⟩
  exact ⟨by norm_num, by norm_num [normSq2D], by norm_num [normSq2D], hp109, hp1, hp2, hmem, Finset.card_pos.mpr ⟨_, hmem⟩⟩

-- Section 2: Cayley-Angle `X^k`-Absorber Harmonics over `ℚ[i]`
def gaussMul2D (α β : ℤ × ℤ) : ℤ × ℤ := (α.1 * β.1 - α.2 * β.2, α.1 * β.2 + α.2 * β.1)
def gaussPow (α : ℤ × ℤ) : ℕ → ℤ × ℤ | 0 => (1, 0) | k + 1 => gaussMul2D (gaussPow α k) α
def qComplexMul (u v : ℚ × ℚ) : ℚ × ℚ := (u.1 * v.1 - u.2 * v.2, u.1 * v.2 + u.2 * v.1)
def qComplexPow (u : ℚ × ℚ) : ℕ → ℚ × ℚ | 0 => (1, 0) | k + 1 => qComplexMul (qComplexPow u k) u
def cayleyU (a b : ℤ) : ℚ × ℚ := (((a : ℚ) ^ 2 - (b : ℚ) ^ 2) / ((a : ℚ) ^ 2 + (b : ℚ) ^ 2), (2 * (a : ℚ) * (b : ℚ)) / ((a : ℚ) ^ 2 + (b : ℚ) ^ 2))
def chebyshevT : ℕ → ℚ → ℚ | 0, _ => 1 | 1, x => x | n + 2, x => 2 * x * chebyshevT (n + 1) x - chebyshevT n x

private lemma gaussPow_normSq_q_ne_zero {a b : ℤ} (h : (a : ℚ) ^ 2 + (b : ℚ) ^ 2 ≠ 0) :
    ∀ k : ℕ, ((gaussPow (a, b) k).1 : ℚ) ^ 2 + ((gaussPow (a, b) k).2 : ℚ) ^ 2 ≠ 0
  | 0 => by simp [gaussPow]
  | k + 1 => by
    have hm : ((gaussMul2D (gaussPow (a, b) k) (a, b)).1 : ℚ) ^ 2 + ((gaussMul2D (gaussPow (a, b) k) (a, b)).2 : ℚ) ^ 2 =
        (((gaussPow (a, b) k).1 : ℚ) ^ 2 + ((gaussPow (a, b) k).2 : ℚ) ^ 2) * ((a : ℚ) ^ 2 + (b : ℚ) ^ 2) := (by unfold gaussMul2D; dsimp only; push_cast; ring)
    rw [gaussPow, hm]; exact mul_ne_zero (gaussPow_normSq_q_ne_zero h k) h

theorem cayleyU_gaussMul2D (α β : ℤ × ℤ) (hα : (α.1 : ℚ) ^ 2 + (α.2 : ℚ) ^ 2 ≠ 0) (hβ : (β.1 : ℚ) ^ 2 + (β.2 : ℚ) ^ 2 ≠ 0) :
    cayleyU (gaussMul2D α β).1 (gaussMul2D α β).2 = qComplexMul (cayleyU α.1 α.2) (cayleyU β.1 β.2) := by
  have hden : ((α.1 : ℚ) * (β.1 : ℚ) - (α.2 : ℚ) * (β.2 : ℚ)) ^ 2 +
      ((α.1 : ℚ) * (β.2 : ℚ) + (α.2 : ℚ) * (β.1 : ℚ)) ^ 2 =
      ((α.1 : ℚ) ^ 2 + (α.2 : ℚ) ^ 2) * ((β.1 : ℚ) ^ 2 + (β.2 : ℚ) ^ 2) := by ring
  unfold cayleyU qComplexMul gaussMul2D; ext <;> dsimp only <;> push_cast <;> rw [hden] <;> field_simp [hα, hβ] <;> ring

theorem cayleyU_gaussPow (a b : ℤ) (h : (a : ℚ) ^ 2 + (b : ℚ) ^ 2 ≠ 0) :
    ∀ k : ℕ, cayleyU (gaussPow (a, b) k).1 (gaussPow (a, b) k).2 = qComplexPow (cayleyU a b) k
  | 0 => by unfold gaussPow qComplexPow cayleyU; ext <;> norm_num
  | k + 1 => by rw [gaussPow, qComplexPow, cayleyU_gaussMul2D _ _ (gaussPow_normSq_q_ne_zero h k) h, cayleyU_gaussPow a b h k]

theorem cayleyU_unit_circle (a b : ℤ) (h : (a : ℚ) ^ 2 + (b : ℚ) ^ 2 ≠ 0) : (cayleyU a b).1 ^ 2 + (cayleyU a b).2 ^ 2 = 1 := by
  unfold cayleyU; dsimp only; field_simp [h]; ring

theorem qComplexPow_re_eq_chebyshevT (u : ℚ × ℚ) (hu : u.1 ^ 2 + u.2 ^ 2 = 1) : ∀ k : ℕ, (qComplexPow u k).1 = chebyshevT k u.1 := by
  intro k; induction k using Nat.strong_induction_on with | ind k ih =>
    rcases k with _ | _ | n
    · rfl
    · simp [qComplexPow, qComplexMul, chebyshevT]
    · have hstep : (qComplexPow u (n + 2)).1 = 2 * u.1 * (qComplexPow u (n + 1)).1 - (qComplexPow u n).1 := by
        simp only [qComplexPow, qComplexMul]; have hs : u.2 ^ 2 = 1 - u.1 ^ 2 := (by linarith)
        calc ((qComplexPow u n).1 * u.1 - (qComplexPow u n).2 * u.2) * u.1 - ((qComplexPow u n).1 * u.2 + (qComplexPow u n).2 * u.1) * u.2
            = (qComplexPow u n).1 * (u.1 ^ 2 - u.2 ^ 2) - 2 * u.1 * (qComplexPow u n).2 * u.2 := by ring
          _ = (qComplexPow u n).1 * (2 * u.1 ^ 2 - 1) - 2 * u.1 * (qComplexPow u n).2 * u.2 := by rw [hs]; ring
          _ = 2 * u.1 * ((qComplexPow u n).1 * u.1 - (qComplexPow u n).2 * u.2) - (qComplexPow u n).1 := by ring
      rw [hstep, chebyshevT, ih (n + 1) (Nat.lt_succ_self _), ih n (Nat.lt_succ_of_lt (Nat.lt_succ_self n))]

theorem cayleyU_gaussPow_re_eq_chebyshevT (a b : ℤ) (h : (a : ℚ) ^ 2 + (b : ℚ) ^ 2 ≠ 0) (k : ℕ) :
    (cayleyU (gaussPow (a, b) k).1 (gaussPow (a, b) k).2).1 = chebyshevT k (cayleyU a b).1 := by
  rw [cayleyU_gaussPow a b h k]; exact qComplexPow_re_eq_chebyshevT (cayleyU a b) (cayleyU_unit_circle a b h) k

-- Section 3: `Route 3D-C` Exact Rational 3D Conformal Inversion
def normSq3D (v : ℚ × ℚ × ℚ) : ℚ := v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2
def inv3D (Rsq : ℚ) (v : ℚ × ℚ × ℚ) : ℚ × ℚ × ℚ := let d := normSq3D v; (Rsq * v.1 / d, Rsq * v.2.1 / d, Rsq * v.2.2 / d)

private lemma normSq3D_pos_of_ne_zero {v : ℚ × ℚ × ℚ} (hv : v ≠ (0, 0, 0)) : 0 < normSq3D v := by
  unfold normSq3D; refine lt_of_le_of_ne (by nlinarith [sq_nonneg v.1, sq_nonneg v.2.1, sq_nonneg v.2.2]) fun h0 => hv ?_
  have h1 : v.1 ^ 2 = 0 := (by nlinarith [sq_nonneg v.2.1, sq_nonneg v.2.2])
  have h2 : v.2.1 ^ 2 = 0 := (by nlinarith [sq_nonneg v.1, sq_nonneg v.2.2])
  have h3 : v.2.2 ^ 2 = 0 := (by nlinarith [sq_nonneg v.1, sq_nonneg v.2.1])
  exact Prod.ext (sq_eq_zero_iff.mp h1) (Prod.ext (sq_eq_zero_iff.mp h2) (sq_eq_zero_iff.mp h3))

theorem inv3D_involutive (Rsq : ℚ) (hR : Rsq ≠ 0) (v : ℚ × ℚ × ℚ) (hv : v ≠ (0, 0, 0)) : inv3D Rsq (inv3D Rsq v) = v := by
  have hd : normSq3D v ≠ 0 := ne_of_gt (normSq3D_pos_of_ne_zero hv)
  have hdin : normSq3D (inv3D Rsq v) = Rsq ^ 2 / normSq3D v := by
    set d := normSq3D v
    change (Rsq * v.1 / d) ^ 2 + (Rsq * v.2.1 / d) ^ 2 + (Rsq * v.2.2 / d) ^ 2 = Rsq ^ 2 / d
    field_simp [hd]; rfl
  change (Rsq * (inv3D Rsq v).1 / normSq3D (inv3D Rsq v), Rsq * (inv3D Rsq v).2.1 / normSq3D (inv3D Rsq v),
    Rsq * (inv3D Rsq v).2.2 / normSq3D (inv3D Rsq v)) = v
  rw [hdin]; unfold inv3D; ext <;> dsimp only <;> field_simp [hR, hd]

theorem inv3D_cylinder_to_hornTorus (Rsq r₀ : ℚ) (hr₀ : r₀ ≠ 0) (x y z : ℚ) (hcyl : x ^ 2 + y ^ 2 = r₀ ^ 2) :
    let (X, Y, Z) := inv3D Rsq (x, y, z); (X ^ 2 + Y ^ 2 + Z ^ 2) ^ 2 = (Rsq ^ 2 / r₀ ^ 2) * (X ^ 2 + Y ^ 2) := by
  have hr₀2 : 0 < r₀ ^ 2 := sq_pos_of_ne_zero hr₀
  have hd : normSq3D (x, y, z) ≠ 0 := (by unfold normSq3D; dsimp only; linarith [sq_nonneg z, hr₀2, hcyl])
  unfold inv3D normSq3D; dsimp only; field_simp [hd, hr₀]
  rw [show x ^ 2 + y ^ 2 + z ^ 2 = r₀ ^ 2 + z ^ 2 by linarith, show x ^ 2 + y ^ 2 = r₀ ^ 2 from hcyl]

theorem hornTorus_nested_flog_disjoint (Rsq r₁ r₂ X Y Z : ℚ) (hR : Rsq ≠ 0) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hne : r₁ ≠ r₂) (hv : (X, Y, Z) ≠ (0, 0, 0))
    (hT₁ : (X ^ 2 + Y ^ 2 + Z ^ 2) ^ 2 = (Rsq ^ 2 / r₁ ^ 2) * (X ^ 2 + Y ^ 2))
    (hT₂ : (X ^ 2 + Y ^ 2 + Z ^ 2) ^ 2 = (Rsq ^ 2 / r₂ ^ 2) * (X ^ 2 + Y ^ 2)) : False := by
  have hXY : X ^ 2 + Y ^ 2 ≠ 0 := by
    intro h0; have hZ2 : Z ^ 2 = 0 := sq_eq_zero_iff.mp (by simpa using (show (0 + Z ^ 2) ^ 2 = 0 by rw [← h0, hT₁, h0, mul_zero]))
    exact hv (Prod.ext (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg Y])) (Prod.ext (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg X])) (sq_eq_zero_iff.mp hZ2)))
  have hdiv : Rsq ^ 2 / r₁ ^ 2 = Rsq ^ 2 / r₂ ^ 2 := mul_right_cancel₀ hXY (hT₁.symm.trans hT₂)
  have hsq_eq : r₁ ^ 2 = r₂ ^ 2 := by field_simp [hR, ne_of_gt hr₁, ne_of_gt hr₂] at hdiv; exact hdiv.symm
  exact (mul_eq_zero.mp (by linarith : (r₁ - r₂) * (r₁ + r₂) = 0)).elim
    (fun hsub => hne (sub_eq_zero.mp hsub)) (fun _ => by linarith)

theorem inv3D_cylinder_nested_flog_disjoint (Rsq r₁ r₂ x₁ y₁ z₁ x₂ y₂ z₂ : ℚ) (hR : Rsq ≠ 0) (hr₁ : 0 < r₁)
    (hr₂ : 0 < r₂) (hne : r₁ ≠ r₂) (hc₁ : x₁ ^ 2 + y₁ ^ 2 = r₁ ^ 2) (hc₂ : x₂ ^ 2 + y₂ ^ 2 = r₂ ^ 2) :
    inv3D Rsq (x₁, y₁, z₁) ≠ inv3D Rsq (x₂, y₂, z₂) := by
  intro heq; have hT₁ := inv3D_cylinder_to_hornTorus Rsq r₁ (ne_of_gt hr₁) x₁ y₁ z₁ hc₁
  have hT₂ := inv3D_cylinder_to_hornTorus Rsq r₂ (ne_of_gt hr₂) x₂ y₂ z₂ hc₂; set p := inv3D Rsq (x₁, y₁, z₁); rw [← heq] at hT₂
  have hp_ne : p ≠ (0, 0, 0) := by
    have hd : normSq3D (x₁, y₁, z₁) ≠ 0 := (by unfold normSq3D; dsimp only; nlinarith [sq_nonneg z₁])
    intro h0; have hX := congrArg Prod.fst h0; have hY := congrArg (fun q : ℚ × ℚ × ℚ => q.2.1) h0
    dsimp only [p, inv3D] at hX hY
    have hx0 : x₁ = 0 := (div_eq_zero_iff.mp hX).elim (fun hm => (mul_eq_zero.mp hm).resolve_left hR) (fun h => absurd h hd)
    have hy0 : y₁ = 0 := (div_eq_zero_iff.mp hY).elim (fun hm => (mul_eq_zero.mp hm).resolve_left hR) (fun h => absurd h hd)
    rw [hx0, hy0] at hc₁; nlinarith
  exact hornTorus_nested_flog_disjoint Rsq r₁ r₂ p.1 p.2.1 p.2.2 hR hr₁ hr₂ hne hp_ne hT₁ hT₂

theorem inv3D_divisorHyperbola_to_lemniscate (Rsq N x y : ℚ) (hN : N ≠ 0) (hxy : x * y = N) :
    let (X, Y, _) := inv3D Rsq (x, y, 0); (X ^ 2 + Y ^ 2) ^ 2 = (Rsq ^ 2 / N) * X * Y := by
  have hd : normSq3D (x, y, 0) ≠ 0 := by
    unfold normSq3D; dsimp only; intro h0
    have hx : x = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg y]); rw [hx, zero_mul] at hxy; exact hN hxy.symm
  set d := normSq3D (x, y, 0)
  unfold inv3D; dsimp only
  change ((Rsq * x / d) ^ 2 + (Rsq * y / d) ^ 2) ^ 2 = (Rsq ^ 2 / N) * (Rsq * x / d) * (Rsq * y / d)
  field_simp [hd, hN]; rw [← hxy]; unfold d normSq3D; dsimp only; ring

end

end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.ComplexOMCAndRational3DInversionBridge
