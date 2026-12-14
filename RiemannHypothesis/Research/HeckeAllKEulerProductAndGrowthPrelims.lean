module

public import RiemannHypothesis.Research.HeckeAllKGaussLatticeAndGrowthPrelims
public import Mathlib.NumberTheory.EulerProduct.ExpLog

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.HeckeAllKEulerProductAndGrowthPrelims

open Complex MeasureTheory Filter Set Topology Metric
open scoped Classical BigOperators
open ExactFlickerTheorem.Topologies.Domains.SignedIntegerDomains
open ExactFlickerTheorem.Topologies.ComplexExtensionTopology
open ExactFlickerTheorem.RiemannHypothesis.Research.ImaginaryModularSignatureAndSpeciesBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.GaussianSpeciesRSCAndHNFBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.ImaginaryCubePhaseFTDMAndExactFlickerBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.ImaginaryLPFGPFOwnershipRulesBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.ImaginaryPrimePulseGeneratorBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.GaussianNineChannelFPSKAndHRegBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.AbelSummationGrowthEngine
open ExactFlickerTheorem.RiemannHypothesis.Research.RealThetaKernelAndAntiderivFTC
open ExactFlickerTheorem.RiemannHypothesis.Research.HeckeAllKGaussLatticeAndGrowthPrelims

@[expose] public section

/-! # All-`k` Hecke Euler Product, Logarithm Series & `ζ_{ℚ(i)}` Bounds (`H1`) -/

private lemma heckeCoeffC_coprime_mul (k : ℕ) {m n : ℕ} (hcop : Nat.Coprime m n) :
    heckeCoeffC k (m * n) = heckeCoeffC k m * heckeCoeffC k n := by
  rcases eq_or_ne m 0 with rfl | hm; · simp [heckeCoeffC]
  rcases eq_or_ne n 0 with rfl | hn; · simp [heckeCoeffC]
  unfold heckeCoeffC; rw [ite_eq_right (mul_ne_zero hm hn), ite_eq_right hm, ite_eq_right hn, Finset.sum_mul_sum, ← Finset.sum_product']
  refine (Finset.sum_bij (fun p _ => gaussPrimaryPart (p.1 * p.2)) ?_ ?_ ?_ ?_).symm
  · rintro ⟨α, β⟩ hp; obtain ⟨hα, hβ⟩ := Finset.mem_product.mp hp
    obtain ⟨hαQ, hαn⟩ := (mem_q1NormFinset_iff m α).mp hα; obtain ⟨hβQ, hβn⟩ := (mem_q1NormFinset_iff n β).mp hβ
    have hne := mul_ne_zero (q1_ne_zero hαQ) (q1_ne_zero hβQ)
    exact (mem_q1NormFinset_iff (m * n) _).mpr ⟨(gaussPrimaryDecompose hne).2.1, by rw [gaussPrimaryPart_normSq hne, gaussNormSq_mul, hαn, hβn]; push_cast; rfl⟩
  · rintro ⟨α₁, β₁⟩ h1 ⟨α₂, β₂⟩ h2 heq; obtain ⟨hα₁, hβ₁⟩ := Finset.mem_product.mp h1; obtain ⟨hα₂, hβ₂⟩ := Finset.mem_product.mp h2
    obtain ⟨hα₁Q, hα₁n⟩ := (mem_q1NormFinset_iff m α₁).mp hα₁; obtain ⟨hβ₁Q, hβ₁n⟩ := (mem_q1NormFinset_iff n β₁).mp hβ₁
    obtain ⟨hα₂Q, hα₂n⟩ := (mem_q1NormFinset_iff m α₂).mp hα₂; obtain ⟨hβ₂Q, hβ₂n⟩ := (mem_q1NormFinset_iff n β₂).mp hβ₂
    dsimp only at heq
    have hd1 := gaussPrimaryDecompose (mul_ne_zero (q1_ne_zero hα₁Q) (q1_ne_zero hβ₁Q)); have hd2 := gaussPrimaryDecompose (mul_ne_zero (q1_ne_zero hα₂Q) (q1_ne_zero hβ₂Q))
    have hmul_eq : α₂ * β₂ = (gaussPrimaryUnit (α₂ * β₂) * gaussConj (gaussPrimaryUnit (α₁ * β₁))) * (α₁ * β₁) := by
      calc α₂ * β₂ = gaussPrimaryUnit (α₂ * β₂) * gaussPrimaryPart (α₂ * β₂) := hd2.2.2.symm
        _ = gaussPrimaryUnit (α₂ * β₂) * (1 * gaussPrimaryPart (α₁ * β₁)) := by rw [heq, one_mul]
        _ = gaussPrimaryUnit (α₂ * β₂) * ((gaussPrimaryUnit (α₁ * β₁) * gaussConj (gaussPrimaryUnit (α₁ * β₁))) * gaussPrimaryPart (α₁ * β₁)) := by rw [gaussUnit_mul_conj hd1.1]
        _ = (gaussPrimaryUnit (α₂ * β₂) * gaussConj (gaussPrimaryUnit (α₁ * β₁))) * (gaussPrimaryUnit (α₁ * β₁) * gaussPrimaryPart (α₁ * β₁)) := by ring
        _ = (gaussPrimaryUnit (α₂ * β₂) * gaussConj (gaussPrimaryUnit (α₁ * β₁))) * (α₁ * β₁) := by rw [hd1.2.2]
    have hα_eq := gauss_q1_eq_of_dvd_same_normSq hα₁Q hα₂Q (hα₁n.trans hα₂n.symm)
      (gauss_dvd_coprime _ α₁ α₂ β₂ rfl (q1_ne_zero hα₁Q) (by rw [hα₁n, hβ₂n, Int.toNat_natCast, Int.toNat_natCast]; exact hcop)
        ⟨gaussPrimaryUnit (α₂ * β₂) * gaussConj (gaussPrimaryUnit (α₁ * β₁)) * β₁, by
          calc α₂ * β₂ = (gaussPrimaryUnit (α₂ * β₂) * gaussConj (gaussPrimaryUnit (α₁ * β₁))) * (α₁ * β₁) := hmul_eq
            _ = α₁ * (gaussPrimaryUnit (α₂ * β₂) * gaussConj (gaussPrimaryUnit (α₁ * β₁)) * β₁) := by ring⟩)
    subst hα_eq
    have hβ_eq := gauss_q1_eq_of_dvd_same_normSq hβ₁Q hβ₂Q (hβ₁n.trans hβ₂n.symm)
      (gauss_dvd_coprime _ β₁ β₂ α₁ rfl (q1_ne_zero hβ₁Q) (by rw [hβ₁n, hα₁n, Int.toNat_natCast, Int.toNat_natCast]; exact hcop.symm)
        ⟨gaussPrimaryUnit (α₁ * β₂) * gaussConj (gaussPrimaryUnit (α₁ * β₁)) * α₁, by
          calc β₂ * α₁ = α₁ * β₂ := by ring
            _ = (gaussPrimaryUnit (α₁ * β₂) * gaussConj (gaussPrimaryUnit (α₁ * β₁))) * (α₁ * β₁) := hmul_eq
            _ = β₁ * (gaussPrimaryUnit (α₁ * β₂) * gaussConj (gaussPrimaryUnit (α₁ * β₁)) * α₁) := by ring⟩)
    rw [hβ_eq]
  · intro γ hγ; obtain ⟨hγQ, hγns⟩ := (mem_q1NormFinset_iff (m * n) γ).mp hγ
    obtain ⟨fs, _, hspec, u, hu, hγ_fac⟩ := exists_isGaussPrimaryFactorization _ γ rfl (by rw [hγns]; exact_mod_cast Nat.mul_pos (Nat.pos_of_ne_zero hm) (Nat.pos_of_ne_zero hn))
    have hsplit : ∀ (l : List (GaussInt × ℕ)) (a b : ℕ), 1 ≤ a → 1 ≤ b → Nat.Coprime a b →
        (∀ pe ∈ l, isGaussPrimaryPrime pe.1 ∧ 1 ≤ pe.2) → gaussNormSq (gaussSigProd l) = ((a * b : ℕ) : ℤ) →
        ∃ α β : GaussInt, gaussInPrimaryQ1 α ∧ gaussNormSq α = (a : ℤ) ∧ gaussInPrimaryQ1 β ∧ gaussNormSq β = (b : ℤ) ∧ gaussPrimaryPart (α * β) = gaussPrimaryPart (gaussSigProd l) := by
      intro l; induction l with
      | nil =>
          intro a b _ _ _ _ hns; unfold gaussSigProd at hns; simp [gaussNormSq] at hns
          exact ⟨1, 1, ⟨by norm_num, by norm_num⟩, by simp [gaussNormSq, (by nlinarith : a = 1)], ⟨by norm_num, by norm_num⟩, by simp [gaussNormSq, (by nlinarith : b = 1)], by simp [gaussSigProd]⟩
      | cons pe rest ih =>
          intro a b ha hb hcop_ab hl hns; obtain ⟨hpe_pr, hpe1⟩ := hl pe List.mem_cons_self
          set q := (gaussNormSq (pe.1 ^ pe.2)).toNat; have hq_eq : (q : ℤ) = gaussNormSq (pe.1 ^ pe.2) := Int.toNat_of_nonneg (gaussNormSq_nonneg _)
          have hq_pos : 0 < q := Int.natCast_pos.mp (by rw [hq_eq, gaussNormSq_pow_eq]; exact pow_pos (by linarith [hpe_pr.2.1]) _)
          have hq_dvd_ab : q ∣ a * b := by
            rw [show gaussSigProd (pe :: rest) = pe.1 ^ pe.2 * gaussSigProd rest from rfl, gaussNormSq_mul, Nat.cast_mul] at hns
            exact ⟨(gaussNormSq (gaussSigProd rest)).toNat, by zify; rw [hq_eq, Int.toNat_of_nonneg (gaussNormSq_nonneg (gaussSigProd rest))]; linarith⟩
          have hq_either : q ∣ a ∨ q ∣ b := by
            rcases gaussPrime_normSq_classify hpe_pr with h11 | ⟨p, hp, _, hp3⟩ | ⟨p, hp, _, hpns⟩
            · have hq2 : q = 2 ^ pe.2 := by zify; rw [hq_eq, gaussNormSq_pow_eq, h11]; simp [gaussNormSq]
              rw [hq2] at hq_dvd_ab ⊢; exact prime_pow_dvd_mul_either Nat.prime_two hpe1 hcop_ab hq_dvd_ab
            · have hqp : q = p ^ (2 * pe.2) := by zify; rw [hq_eq, gaussNormSq_pow_eq, hp3, pow_mul]; simp [gaussNormSq, sq]
              rw [hqp] at hq_dvd_ab ⊢; exact prime_pow_dvd_mul_either hp (by linarith) hcop_ab hq_dvd_ab
            · have hqp : q = p ^ pe.2 := by zify; rw [hq_eq, gaussNormSq_pow_eq, hpns]
              rw [hqp] at hq_dvd_ab ⊢; exact prime_pow_dvd_mul_either hp hpe1 hcop_ab hq_dvd_ab
          have hrest_ns : ((gaussNormSq (gaussSigProd rest)).toNat : ℤ) = gaussNormSq (gaussSigProd rest) := Int.toNat_of_nonneg (gaussNormSq_nonneg _)
          have hprod_rest : q * (gaussNormSq (gaussSigProd rest)).toNat = a * b := by
            zify; rw [hq_eq, hrest_ns]
            rw [show gaussSigProd (pe :: rest) = pe.1 ^ pe.2 * gaussSigProd rest from rfl, gaussNormSq_mul, Nat.cast_mul] at hns
            exact hns
          have hpe_ne : pe.1 ^ pe.2 ≠ 0 := pow_ne_zero _ ((gaussNormSq_pos_iff _).mp (by linarith [hpe_pr.2.1]))
          have hrest_ne : gaussSigProd rest ≠ 0 := fun h0 => by
            have h0nat : (gaussNormSq (gaussSigProd rest)).toNat = 0 := by rw [h0]; rfl
            rw [h0nat, mul_zero] at hprod_rest; nlinarith [Nat.mul_pos ha hb]
          rcases hq_either with ⟨a', rfl⟩ | ⟨b', rfl⟩
          · have ha'1 : 1 ≤ a' := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at ha; linarith
            obtain ⟨α', β, hα'Q, hα'n, hβQ, hβn, hpp⟩ := ih a' b ha'1 hb (hcop_ab.coprime_dvd_left ⟨q, mul_comm _ _⟩) (fun x hx => hl x (List.mem_cons_of_mem _ hx))
              (by rw [← hrest_ns]; exact_mod_cast mul_left_cancel₀ hq_pos.ne' (by linarith : q * (gaussNormSq (gaussSigProd rest)).toNat = q * (a' * b)))
            have hne := mul_ne_zero hpe_ne (q1_ne_zero hα'Q)
            refine ⟨gaussPrimaryPart (pe.1 ^ pe.2 * α'), β, (gaussPrimaryDecompose hne).2.1, by rw [gaussPrimaryPart_normSq hne, gaussNormSq_mul, ← hq_eq, hα'n]; push_cast; rfl, hβQ, hβn, ?_⟩
            rw [gaussPrimaryPart_mul_primaryPart hne (q1_ne_zero hβQ), mul_assoc, mul_comm (pe.1 ^ pe.2),
              ← gaussPrimaryPart_mul_primaryPart (mul_ne_zero (q1_ne_zero hα'Q) (q1_ne_zero hβQ)) hpe_ne, hpp,
              gaussPrimaryPart_mul_primaryPart hrest_ne hpe_ne, mul_comm _ (pe.1 ^ pe.2)]; rfl
          · have hb'1 : 1 ≤ b' := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hb; linarith
            obtain ⟨α, β', hαQ, hαn, hβ'Q, hβ'n, hpp⟩ := ih a b' ha hb'1 (hcop_ab.coprime_dvd_right ⟨q, mul_comm _ _⟩) (fun x hx => hl x (List.mem_cons_of_mem _ hx))
              (by rw [← hrest_ns]; exact_mod_cast mul_left_cancel₀ hq_pos.ne' (by linarith : q * (gaussNormSq (gaussSigProd rest)).toNat = q * (a * b')))
            have hne := mul_ne_zero hpe_ne (q1_ne_zero hβ'Q)
            refine ⟨α, gaussPrimaryPart (pe.1 ^ pe.2 * β'), hαQ, hαn, (gaussPrimaryDecompose hne).2.1, by rw [gaussPrimaryPart_normSq hne, gaussNormSq_mul, ← hq_eq, hβ'n]; push_cast; rfl, ?_⟩
            rw [mul_comm α _, gaussPrimaryPart_mul_primaryPart hne (q1_ne_zero hαQ), mul_comm (pe.1 ^ pe.2 * β') α,
              ← mul_assoc, mul_comm α (pe.1 ^ pe.2), mul_assoc, mul_comm (pe.1 ^ pe.2),
              ← gaussPrimaryPart_mul_primaryPart (mul_ne_zero (q1_ne_zero hαQ) (q1_ne_zero hβ'Q)) hpe_ne, hpp,
              gaussPrimaryPart_mul_primaryPart hrest_ne hpe_ne, mul_comm _ (pe.1 ^ pe.2)]; rfl
    have hsig_ns : gaussNormSq (gaussSigProd fs) = ((m * n : ℕ) : ℤ) := by have h := congrArg gaussNormSq hγ_fac; rw [gaussNormSq_mul, hu, one_mul, hγns] at h; exact h.symm
    obtain ⟨α, β, hαQ, hαn, hβQ, hβn, hpp⟩ := hsplit fs m n (Nat.pos_of_ne_zero hm) (Nat.pos_of_ne_zero hn) hcop hspec hsig_ns
    have hsig_ne : gaussSigProd fs ≠ 0 := fun h0 => by
      rw [h0] at hsig_ns; simp [gaussNormSq] at hsig_ns
      exact hsig_ns.elim hm hn
    refine ⟨(α, β), Finset.mem_product.mpr ⟨(mem_q1NormFinset_iff m α).mpr ⟨hαQ, hαn⟩, (mem_q1NormFinset_iff n β).mpr ⟨hβQ, hβn⟩⟩,
      hpp.trans (gauss_q1_eq_of_dvd_same_normSq (gaussPrimaryDecompose hsig_ne).2.1 hγQ (by rw [gaussPrimaryPart_normSq hsig_ne]; linarith) ⟨u * gaussPrimaryUnit (gaussSigProd fs), ?_⟩)⟩
    calc γ = u * gaussSigProd fs := hγ_fac
      _ = u * (gaussPrimaryUnit (gaussSigProd fs) * gaussPrimaryPart (gaussSigProd fs)) := by rw [(gaussPrimaryDecompose hsig_ne).2.2]
      _ = gaussPrimaryPart (gaussSigProd fs) * (u * gaussPrimaryUnit (gaussSigProd fs)) := by ring
  · rintro ⟨α, β⟩ hp; dsimp only; obtain ⟨hα, hβ⟩ := Finset.mem_product.mp hp
    have hαne := q1_ne_zero ((mem_q1NormFinset_iff m α).mp hα).1; have hβne := q1_ne_zero ((mem_q1NormFinset_iff n β).mp hβ).1
    rw [heckePsi_primaryPart k (mul_ne_zero hαne hβne), heckePsi_mul k hαne hβne]

private lemma heckeCoeffC_prime_pow (k : ℕ) (p : Nat.Primes) (e : ℕ) :
    (p.1 = 2 → heckeCoeffC k (2 ^ e) = (heckePsi k ⟨1, 1⟩) ^ e) ∧
    (p.1 % 4 = 3 → heckeCoeffC k (p.1 ^ e) = if e % 2 = 0 then 1 else 0) ∧
    (∀ hp1 : p.1 % 4 = 1, heckeCoeffC k (p.1 ^ e) = ∑ a ∈ Finset.range (e + 1), (heckePsi k (splitPrimePair p.1 p.2 hp1).1) ^ a * (heckePsi k (splitPrimePair p.1 p.2 hp1).2) ^ (e - a)) := by
  have hp_pos := p.2.pos; have hpe_pos := pow_pos hp_pos e
  have hfac_mem : ∀ α ∈ q1NormFinset (p.1 ^ e), ∃ fs, IsGaussPrimaryFactorization α fs ∧
      ∀ pe ∈ fs, (p.1 = 2 → pe.1 = ⟨1, 1⟩) ∧ (p.1 % 4 = 3 → pe.1 = ⟨(p.1 : ℤ), 0⟩) ∧
        (∀ hp1 : p.1 % 4 = 1, pe.1 = (splitPrimePair p.1 p.2 hp1).1 ∨ pe.1 = (splitPrimePair p.1 p.2 hp1).2) := fun α hα => by
    obtain ⟨_, hns⟩ := (mem_q1NormFinset_iff (p.1 ^ e) α).mp hα
    obtain ⟨fs, hpw, hspec, u, hu, hα_fac⟩ := exists_isGaussPrimaryFactorization _ α rfl (by rw [hns]; exact_mod_cast hpe_pos)
    refine ⟨fs, ⟨hpw, hspec, u, hu, hα_fac⟩, fun pe hpe => ?_⟩
    have hpe_pr := (hspec pe hpe).1; have hpe_nn : 0 ≤ gaussNormSq pe.1 := by linarith [hpe_pr.2.1]
    have hpe_dvd : pe.1 ∣ α := by
      have hd : pe.1 ∣ gaussSigProd fs := by
        clear * - hpe hspec; induction fs with
        | nil => simp at hpe
        | cons x xs ih =>
            unfold gaussSigProd; rw [List.map_cons, List.prod_cons]
            exact (List.mem_cons.mp hpe).elim (fun hx => dvd_mul_of_dvd_left (hx ▸ dvd_pow_self _ (Nat.one_le_iff_ne_zero.mp (hx ▸ (hspec x List.mem_cons_self).2))) _)
              (fun hx => dvd_mul_of_dvd_right (ih (fun y hy => hspec y (List.mem_cons_of_mem _ hy)) hx) _)
      rcases hd with ⟨c, hc⟩; exact ⟨u * c, by rw [hα_fac, hc]; ring⟩
    have hns_dvd : (gaussNormSq pe.1).toNat ∣ p.1 ^ e := by
      rcases hpe_dvd with ⟨c, hc⟩
      exact ⟨(gaussNormSq c).toNat, by zify; rw [Int.toNat_of_nonneg hpe_nn, Int.toNat_of_nonneg (gaussNormSq_nonneg c), ← gaussNormSq_mul, ← hc, hns]; simp⟩
    have hq_eq_p : ∀ {q : ℕ}, Nat.Prime q → q ∣ p.1 ^ e → q = p.1 := fun hq hd => (p.2.eq_one_or_self_of_dvd _ (hq.dvd_of_dvd_pow hd)).resolve_left hq.ne_one
    rcases gaussPrime_normSq_classify hpe_pr with h11 | ⟨q, hq, hq3, hq_eq⟩ | ⟨q, hq, hq1, hqns⟩
    · have h2p := hq_eq_p Nat.prime_two (by rw [h11] at hns_dvd; simpa [gaussNormSq] using hns_dvd)
      exact ⟨fun _ => h11, fun h3 => by rw [← h2p] at h3; norm_num at h3, fun h1 => by rw [← h2p] at h1; norm_num at h1⟩
    · have hq_ns : (gaussNormSq pe.1).toNat = q ^ 2 := by zify; rw [Int.toNat_of_nonneg hpe_nn, hq_eq]; simp [gaussNormSq, sq]
      rw [hq_ns] at hns_dvd; obtain rfl := hq_eq_p hq (dvd_trans ⟨q, by ring⟩ hns_dvd)
      exact ⟨fun h2 => by rw [h2] at hq3; norm_num at hq3, fun _ => hq_eq, fun h1 => by rw [h1] at hq3; norm_num at hq3⟩
    · obtain rfl := hq_eq_p hq (by zify at hns_dvd; rw [Int.toNat_of_nonneg hpe_nn, hqns] at hns_dvd; exact Int.natCast_dvd_natCast.mp hns_dvd)
      refine ⟨fun h2 => by rw [h2] at hq1; norm_num at hq1, fun h3 => by rw [h3] at hq1; norm_num at hq1, fun hp1 => ?_⟩
      have hsp := splitPrimePair_spec p.2 hp1
      have hpe_dvd_p : pe.1 ∣ (⟨(p.1 : ℤ), 0⟩ : GaussInt) := ⟨gaussConj pe.1, by rw [← hqns]; exact GaussInt.ext (by simp [gaussConj, gaussNormSq]) (by simp [gaussConj]; ring)⟩
      rw [hsp.2.2.2.2.2] at hpe_dvd_p
      have hd12 : pe.1 ∣ (splitPrimePair p.1 p.2 hp1).1 * (splitPrimePair p.1 p.2 hp1).2 := by
        rcases hpe_dvd_p with ⟨c, hc⟩
        set pr1 := (splitPrimePair p.1 p.2 hp1).1; set pr2 := (splitPrimePair p.1 p.2 hp1).2
        have hπc_ne : gaussConj pr1 ≠ 0 := fun h0 => by have h0ns := congrArg gaussNormSq h0; rw [show gaussNormSq (gaussConj pr1) = gaussNormSq pr1 by unfold gaussNormSq gaussConj; ring, hsp.2.2.1] at h0ns; simp [gaussNormSq] at h0ns; linarith [hp_pos]
        set u₀ := gaussPrimaryUnit (gaussConj pr1); have huc := gaussUnit_mul_conj (gaussPrimaryDecompose hπc_ne).1
        refine ⟨gaussConj u₀ * c, ?_⟩
        calc pr1 * pr2 = (u₀ * gaussConj u₀) * (pr1 * pr2) := by rw [huc, one_mul]
          _ = gaussConj u₀ * (u₀ * (pr1 * pr2)) := by ring
          _ = gaussConj u₀ * (pe.1 * c) := by rw [hc]
          _ = pe.1 * (gaussConj u₀ * c) := by ring
      exact (isGaussPrimaryPrime_dvd_mul hpe_pr hd12).elim (fun h1 => Or.inl (hsp.1.2.2 pe.1 hpe_pr.1 hpe_pr.2.1 h1)) (fun h2 => Or.inr (hsp.2.1.2.2 pe.1 hpe_pr.1 hpe_pr.2.1 h2))
  have h_e0 : ∀ {q : ℕ}, 2 ≤ q → q ^ e = 1 → e = 0 := fun {q} hq h1 => by by_contra hne; have : q ^ 1 ≤ q ^ e := Nat.pow_le_pow_right (by linarith) (Nat.one_le_iff_ne_zero.mpr hne); linarith
  have hlist1 : ∀ {l : List (GaussInt × ℕ)} {π₀ : GaussInt}, l.Pairwise (fun a b => gaussLexLT a.1 b.1) → (∀ pe ∈ l, pe.1 = π₀) → l = [] ∨ ∃ c, l = [(π₀, c)] := fun {l} {π₀} hpw hall => by
    rcases l with _ | ⟨⟨π, c⟩, _ | ⟨⟨π', c'⟩, _⟩⟩
    · exact Or.inl rfl
    · have hπ0 : π = π₀ := hall (π, c) List.mem_cons_self; rw [hπ0]; exact Or.inr ⟨c, rfl⟩
    · have h1 := hall (π, c) List.mem_cons_self; have h2 := hall (π', c') (List.mem_cons_of_mem _ List.mem_cons_self)
      have hlt := (List.pairwise_cons.mp hpw).1 (π', c') List.mem_cons_self
      dsimp only at h1 h2 hlt; rw [h1, h2] at hlt; exact False.elim (gaussLexLT_irrefl π₀ hlt)
  refine ⟨fun hp2 => ?_, fun hp3 => ?_, fun hp1 => ?_⟩
  · have h11 : (⟨1, 1⟩ : GaussInt) ≠ 0 := fun h0 => by have := congrArg GaussInt.re h0; norm_num at this
    have hq1_eq : q1NormFinset (2 ^ e) = {gaussPrimaryPart ((⟨1, 1⟩ : GaussInt) ^ e)} := by
      ext α; constructor
      · intro hα; obtain ⟨fs, ⟨hpw, _, u, hu, hα_fac⟩, hfs⟩ := hfac_mem α (hp2 ▸ hα)
        have hns := ((mem_q1NormFinset_iff (2 ^ e) α).mp hα).2; have hpe_ne := pow_ne_zero e h11
        refine Finset.mem_singleton.mpr (gauss_q1_eq_of_dvd_same_normSq ((mem_q1NormFinset_iff _ _).mp hα).1 (gaussPrimaryDecompose hpe_ne).2.1
          (by rw [gaussPrimaryPart_normSq hpe_ne, gaussNormSq_pow_eq, show gaussNormSq ⟨1, 1⟩ = 2 by simp [gaussNormSq], hns]; push_cast; rfl) ?_)
        rcases hlist1 hpw (fun pe hpe => (hfs pe hpe).1 hp2) with rfl | ⟨c, rfl⟩
        · have h2e1 : (2 : ℕ) ^ e = 1 := Int.ofNat.inj <| by
            calc ((2 ^ e : ℕ) : ℤ) = gaussNormSq α := hns.symm
              _ = 1 := by rw [hα_fac, gaussNormSq_mul, hu]; simp [gaussSigProd, gaussNormSq]
          obtain rfl : e = 0 := h_e0 (q := 2) (by norm_num) h2e1
          refine ⟨gaussConj u * gaussPrimaryPart 1, ?_⟩
          calc gaussPrimaryPart ((⟨1, 1⟩ : GaussInt) ^ 0) = 1 * gaussPrimaryPart 1 := by rw [pow_zero, one_mul]
            _ = (u * gaussConj u) * gaussPrimaryPart 1 := by rw [gaussUnit_mul_conj hu]
            _ = (u * gaussSigProd []) * (gaussConj u * gaussPrimaryPart 1) := by unfold gaussSigProd; simp; ring
            _ = α * (gaussConj u * gaussPrimaryPart 1) := by rw [← hα_fac]
        · have h := congrArg gaussNormSq hα_fac; rw [gaussNormSq_mul, hu, one_mul, hns] at h
          unfold gaussSigProd at h; simp [gaussNormSq_pow_eq, show gaussNormSq ⟨1, 1⟩ = 2 by simp [gaussNormSq]] at h
          obtain rfl : c = e := h.symm
          refine ⟨gaussConj u * gaussConj (gaussPrimaryUnit ((⟨1, 1⟩ : GaussInt) ^ c)), ?_⟩
          have hd := gaussPrimaryDecompose hpe_ne; have huc' := gaussUnit_mul_conj hd.1
          calc gaussPrimaryPart ((⟨1, 1⟩ : GaussInt) ^ c) = (gaussPrimaryUnit ((⟨1, 1⟩ : GaussInt) ^ c) * gaussConj (gaussPrimaryUnit ((⟨1, 1⟩ : GaussInt) ^ c))) * gaussPrimaryPart ((⟨1, 1⟩ : GaussInt) ^ c) := by rw [huc', one_mul]
            _ = gaussConj (gaussPrimaryUnit ((⟨1, 1⟩ : GaussInt) ^ c)) * (gaussPrimaryUnit ((⟨1, 1⟩ : GaussInt) ^ c) * gaussPrimaryPart ((⟨1, 1⟩ : GaussInt) ^ c)) := by ring
            _ = (u * gaussConj u) * (gaussConj (gaussPrimaryUnit ((⟨1, 1⟩ : GaussInt) ^ c)) * ((⟨1, 1⟩ : GaussInt) ^ c)) := by rw [hd.2.2, gaussUnit_mul_conj hu, one_mul]
            _ = (u * gaussSigProd [(⟨1, 1⟩, c)]) * (gaussConj u * gaussConj (gaussPrimaryUnit ((⟨1, 1⟩ : GaussInt) ^ c))) := by unfold gaussSigProd; simp; ring
            _ = α * (gaussConj u * gaussConj (gaussPrimaryUnit ((⟨1, 1⟩ : GaussInt) ^ c))) := by rw [← hα_fac]
      · intro hα; rw [Finset.mem_singleton.mp hα]; have hpe_ne := pow_ne_zero e h11
        exact (mem_q1NormFinset_iff _ _).mpr ⟨(gaussPrimaryDecompose hpe_ne).2.1, by rw [gaussPrimaryPart_normSq hpe_ne, gaussNormSq_pow_eq, show gaussNormSq ⟨1, 1⟩ = 2 by simp [gaussNormSq]]; push_cast; rfl⟩
    unfold heckeCoeffC; rw [ite_eq_right (pow_ne_zero e (by norm_num)), hq1_eq, Finset.sum_singleton, heckePsi_primaryPart k (pow_ne_zero e h11), heckePsi_pow k h11 e]
  · by_cases hev : e % 2 = 0
    · rw [ite_eq_left hev]; obtain ⟨j, hj⟩ := Nat.dvd_of_mod_eq_zero hev
      have hq1_eq : q1NormFinset (p.1 ^ e) = {(⟨(p.1 ^ j : ℤ), 0⟩ : GaussInt)} := by
        ext α; constructor
        · intro hα; obtain ⟨fs, ⟨hpw, _, u, hu, hα_fac⟩, hfs⟩ := hfac_mem α hα; have hns := ((mem_q1NormFinset_iff (p.1 ^ e) α).mp hα).2
          refine Finset.mem_singleton.mpr (gauss_q1_eq_of_dvd_same_normSq ((mem_q1NormFinset_iff _ _).mp hα).1 ⟨Int.natCast_pos.mpr (pow_pos hp_pos j), le_rfl⟩
            (by rw [hns, hj]; unfold gaussNormSq; push_cast; rw [← pow_add, ← two_mul]; rfl) ?_)
          rcases hlist1 hpw (fun pe hpe => (hfs pe hpe).2.1 hp3) with rfl | ⟨c, rfl⟩
          · have hpe1 : p.1 ^ e = 1 := Int.ofNat.inj <| by
              calc ((p.1 ^ e : ℕ) : ℤ) = gaussNormSq α := hns.symm
                _ = 1 := by rw [hα_fac, gaussNormSq_mul, hu]; simp [gaussSigProd, gaussNormSq]
            obtain rfl : e = 0 := h_e0 p.2.two_le hpe1
            have hj0 : j = 0 := by linarith
            subst hj0; refine ⟨gaussConj u, ?_⟩
            calc (⟨(p.1 ^ 0 : ℤ), 0⟩ : GaussInt) = 1 := by simp; rfl
              _ = u * gaussConj u := (gaussUnit_mul_conj hu).symm
              _ = (u * gaussSigProd []) * gaussConj u := by unfold gaussSigProd; simp
              _ = α * gaussConj u := by rw [← hα_fac]
          · have h := congrArg gaussNormSq hα_fac; rw [gaussNormSq_mul, hu, one_mul, hns, hj] at h
            unfold gaussSigProd at h; simp [gaussNormSq_pow_eq, show gaussNormSq ⟨(p.1 : ℤ), 0⟩ = (p.1 : ℤ) ^ 2 by simp [gaussNormSq, sq], ← pow_mul] at h
            have hcj : c = j := by have h2 := Nat.pow_right_injective p.2.one_lt (Int.natCast_inj.mp (by push_cast; exact h)); linarith
            subst hcj; refine ⟨gaussConj u, ?_⟩
            calc (⟨(p.1 ^ c : ℤ), 0⟩ : GaussInt) = 1 * ⟨((p.1 ^ c : ℕ) : ℤ), 0⟩ := by push_cast; rw [one_mul]
              _ = (u * gaussConj u) * ((⟨(p.1 : ℤ), 0⟩ : GaussInt) ^ c) := by rw [gaussUnit_mul_conj hu, gaussInt_ofNat_pow]
              _ = (u * gaussSigProd [(⟨(p.1 : ℤ), 0⟩, c)]) * gaussConj u := by unfold gaussSigProd; simp; ring
              _ = α * gaussConj u := by rw [← hα_fac]
        · intro hα; rw [Finset.mem_singleton.mp hα]; exact (mem_q1NormFinset_iff _ _).mpr ⟨⟨Int.natCast_pos.mpr (pow_pos hp_pos j), le_rfl⟩, by rw [hj]; unfold gaussNormSq; push_cast; rw [← pow_add, ← two_mul]; rfl⟩
      unfold heckeCoeffC; rw [ite_eq_right hpe_pos.ne', hq1_eq, Finset.sum_singleton]; unfold heckePsi; rw [g2c_eq]; simp [gaussNormSq]
      rw [← pow_mul, ← pow_add, ← two_mul, ← pow_mul, show j * (4 * k) = 2 * j * (2 * k) by ring, div_self (pow_ne_zero _ (Nat.cast_ne_zero.mpr hp_pos.ne'))]
    · rw [ite_eq_right hev]; unfold heckeCoeffC; rw [ite_eq_right hpe_pos.ne']; refine Finset.sum_eq_zero fun α hα => False.elim ?_
      obtain ⟨fs, ⟨hpw, _, u, hu, hα_fac⟩, hfs⟩ := hfac_mem α hα; have hns := ((mem_q1NormFinset_iff (p.1 ^ e) α).mp hα).2
      rcases hlist1 hpw (fun pe hpe => (hfs pe hpe).2.1 hp3) with rfl | ⟨c, rfl⟩
      · have hpe1 : p.1 ^ e = 1 := Int.ofNat.inj <| by
          calc ((p.1 ^ e : ℕ) : ℤ) = gaussNormSq α := hns.symm
            _ = 1 := by rw [hα_fac, gaussNormSq_mul, hu]; simp [gaussSigProd, gaussNormSq]
        exact hev (by rw [h_e0 p.2.two_le hpe1])
      · have h := congrArg gaussNormSq hα_fac; rw [gaussNormSq_mul, hu, one_mul, hns] at h
        unfold gaussSigProd at h; simp [gaussNormSq_pow_eq, show gaussNormSq ⟨(p.1 : ℤ), 0⟩ = (p.1 : ℤ) ^ 2 by simp [gaussNormSq, sq], ← pow_mul] at h
        have h2 := Nat.pow_right_injective p.2.one_lt (Int.natCast_inj.mp (by push_cast; exact h))
        exact hev (by rw [h2]; simp)
  · set pr := splitPrimePair p.1 p.2 hp1; have hsp := splitPrimePair_spec p.2 hp1; have hπ₁_ne := q1_ne_zero hsp.1.1; have hπ₂_ne := q1_ne_zero hsp.2.1.1
    unfold heckeCoeffC; rw [ite_eq_right hpe_pos.ne']; refine (Finset.sum_bij (fun a _ => gaussPrimaryPart (pr.1 ^ a * pr.2 ^ (e - a))) ?_ ?_ ?_ ?_).symm
    · intro a ha; have hne := mul_ne_zero (pow_ne_zero a hπ₁_ne) (pow_ne_zero (e - a) hπ₂_ne)
      exact (mem_q1NormFinset_iff (p.1 ^ e) _).mpr ⟨(gaussPrimaryDecompose hne).2.1, by rw [gaussPrimaryPart_normSq hne, gaussNormSq_mul, gaussNormSq_pow_eq, gaussNormSq_pow_eq, hsp.2.2.1, hsp.2.2.2.1, ← pow_add, Nat.add_sub_cancel' (Nat.lt_succ_iff.mp (Finset.mem_range.mp ha))]; push_cast; rfl⟩
    · intro a _ b _ heq; by_contra hne
      have hpow_dvd : ∀ x y : ℕ, x < y → gaussPrimaryPart (pr.1 ^ x * pr.2 ^ (e - x)) = gaussPrimaryPart (pr.1 ^ y * pr.2 ^ (e - y)) → False := fun x y hxy heq' => by
        have hdx := gaussPrimaryDecompose (mul_ne_zero (pow_ne_zero x hπ₁_ne) (pow_ne_zero (e - x) hπ₂_ne))
        have hdy := gaussPrimaryDecompose (mul_ne_zero (pow_ne_zero y hπ₁_ne) (pow_ne_zero (e - y) hπ₂_ne))
        set ux := gaussPrimaryUnit (pr.1 ^ x * pr.2 ^ (e - x)); set uy := gaussPrimaryUnit (pr.1 ^ y * pr.2 ^ (e - y))
        have hmul : pr.1 ^ x * pr.2 ^ (e - x) = (ux * gaussConj uy) * (pr.1 ^ y * pr.2 ^ (e - y)) := by
          calc pr.1 ^ x * pr.2 ^ (e - x) = ux * gaussPrimaryPart (pr.1 ^ x * pr.2 ^ (e - x)) := hdx.2.2.symm
            _ = ux * gaussPrimaryPart (pr.1 ^ y * pr.2 ^ (e - y)) := by rw [heq']
            _ = ux * ((gaussConj uy * uy) * gaussPrimaryPart (pr.1 ^ y * pr.2 ^ (e - y))) := by rw [mul_comm (gaussConj uy) uy, gaussUnit_mul_conj hdy.1, one_mul]
            _ = (ux * gaussConj uy) * (uy * gaussPrimaryPart (pr.1 ^ y * pr.2 ^ (e - y))) := by ring
            _ = (ux * gaussConj uy) * (pr.1 ^ y * pr.2 ^ (e - y)) := by rw [hdy.2.2]
        have hsub_eq : pr.1 ^ x * (pr.1 ^ (y - x) * (ux * gaussConj uy * pr.2 ^ (e - y))) = (ux * gaussConj uy) * (pr.1 ^ y * pr.2 ^ (e - y)) := by
          rw [← mul_assoc (pr.1 ^ x), ← pow_add, Nat.add_sub_cancel' hxy.le]; ring
        have hd_pow : pr.1 ^ (y - x) ∣ pr.2 ^ (e - x) := ⟨ux * gaussConj uy * pr.2 ^ (e - y), sub_eq_zero.mp ((eq_zero_or_eq_zero_of_mul_eq_zero (by rw [mul_sub, hsub_eq, hmul, sub_self])).resolve_left (pow_ne_zero x hπ₁_ne))⟩
        have h12 : pr.1 ∣ pr.2 := by
          have hd1 := dvd_trans (dvd_pow_self pr.1 (Nat.sub_ne_zero_of_lt hxy)) hd_pow; clear * - hsp hd1
          have hind : ∀ m : ℕ, pr.1 ∣ pr.2 ^ m → pr.1 ∣ pr.2 := fun m => by
            induction m with
            | zero =>
                intro h0; rw [pow_zero] at h0; rcases h0 with ⟨c, hc⟩
                have h1 := congrArg gaussNormSq hc; rw [gaussNormSq_mul, show gaussNormSq 1 = 1 from rfl] at h1
                linarith [hsp.1.2.1, Int.le_of_dvd one_pos ⟨gaussNormSq c, h1⟩]
            | succ m ih => intro hsucc; rw [pow_succ] at hsucc; exact (isGaussPrimaryPrime_dvd_mul hsp.1 hsucc).elim ih id
          exact hind (e - x) hd1
        exact hsp.2.2.2.2.1 (hsp.2.1.2.2 pr.1 hsp.1.1 hsp.1.2.1 h12)
      rcases lt_or_gt_of_ne hne with hab | hba <;> [exact hpow_dvd a b hab heq; exact hpow_dvd b a hba heq.symm]
    · intro α hα; obtain ⟨fs, ⟨hpw, _, u, hu, hα_fac⟩, hfs⟩ := hfac_mem α hα; have hns := ((mem_q1NormFinset_iff (p.1 ^ e) α).mp hα).2
      have hlist2 : ∀ {l : List (GaussInt × ℕ)}, l.Pairwise (fun a b => gaussLexLT a.1 b.1) → (∀ pe ∈ l, pe.1 = pr.1 ∨ pe.1 = pr.2) → ∃ a b : ℕ, gaussSigProd l = pr.1 ^ a * pr.2 ^ b := fun {l} hpw2 hall2 => by
        rcases l with _ | ⟨⟨π₁', c₁⟩, _ | ⟨⟨π₂', c₂⟩, _ | ⟨⟨π₃', c₃⟩, _⟩⟩⟩
        · exact ⟨0, 0, by unfold gaussSigProd; simp⟩
        · rcases hall2 (π₁', c₁) List.mem_cons_self with rfl | rfl <;> [exact ⟨c₁, 0, by unfold gaussSigProd; simp⟩; exact ⟨0, c₁, by unfold gaussSigProd; simp⟩]
        · have hne12 : π₁' ≠ π₂' := fun heq => gaussLexLT_irrefl π₁' (heq ▸ (List.pairwise_cons.mp hpw2).1 _ List.mem_cons_self)
          rcases hall2 (π₁', c₁) List.mem_cons_self with rfl | rfl <;> rcases hall2 (π₂', c₂) (List.mem_cons_of_mem _ List.mem_cons_self) with rfl | rfl
          · exact absurd rfl hne12
          · exact ⟨c₁, c₂, by unfold gaussSigProd; simp⟩
          · exact ⟨c₂, c₁, by unfold gaussSigProd; simp; ring⟩
          · exact absurd rfl hne12
        · have h12 := (List.pairwise_cons.mp hpw2).1 (π₂', c₂) List.mem_cons_self
          have h13 := (List.pairwise_cons.mp hpw2).1 (π₃', c₃) (List.mem_cons_of_mem _ List.mem_cons_self)
          have h23 := (List.pairwise_cons.mp (List.pairwise_cons.mp hpw2).2).1 (π₃', c₃) List.mem_cons_self
          rcases hall2 (π₁', c₁) List.mem_cons_self with rfl | rfl <;> rcases hall2 (π₂', c₂) (List.mem_cons_of_mem _ List.mem_cons_self) with rfl | rfl <;>
            rcases hall2 (π₃', c₃) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) with rfl | rfl <;>
            exact False.elim (gaussLexLT_irrefl _ (by first | exact h12 | exact h13 | exact h23))
      obtain ⟨a, b, hsig⟩ := hlist2 hpw (fun pe hpe => (hfs pe hpe).2.2 hp1)
      have h := congrArg gaussNormSq hα_fac; rw [gaussNormSq_mul, hu, one_mul, hns, hsig, gaussNormSq_mul, gaussNormSq_pow_eq, gaussNormSq_pow_eq, hsp.2.2.1, hsp.2.2.2.1, ← pow_add] at h
      have hab : a + b = e := Nat.pow_right_injective p.2.one_lt (Int.natCast_inj.mp (by push_cast; exact h.symm))
      have hne := mul_ne_zero (pow_ne_zero a hπ₁_ne) (pow_ne_zero b hπ₂_ne)
      refine ⟨a, Finset.mem_range.mpr (by linarith), ?_⟩; rw [show e - a = b by rw [← hab, Nat.add_sub_cancel_left]]; symm
      have hd := gaussPrimaryDecompose hne
      refine gauss_q1_eq_of_dvd_same_normSq ((mem_q1NormFinset_iff _ _).mp hα).1 hd.2.1
        (by rw [gaussPrimaryPart_normSq hne, gaussNormSq_mul, gaussNormSq_pow_eq, gaussNormSq_pow_eq, hsp.2.2.1, hsp.2.2.2.1, ← pow_add, hab, hns]; push_cast; rfl)
        ⟨gaussConj u * gaussConj (gaussPrimaryUnit (pr.1 ^ a * pr.2 ^ b)), ?_⟩
      calc gaussPrimaryPart (pr.1 ^ a * pr.2 ^ b) = (gaussPrimaryUnit (pr.1 ^ a * pr.2 ^ b) * gaussConj (gaussPrimaryUnit (pr.1 ^ a * pr.2 ^ b))) * gaussPrimaryPart (pr.1 ^ a * pr.2 ^ b) := by rw [gaussUnit_mul_conj hd.1, one_mul]
        _ = (u * gaussConj u) * (gaussConj (gaussPrimaryUnit (pr.1 ^ a * pr.2 ^ b)) * (gaussPrimaryUnit (pr.1 ^ a * pr.2 ^ b) * gaussPrimaryPart (pr.1 ^ a * pr.2 ^ b))) := by rw [gaussUnit_mul_conj hu, one_mul]; ring
        _ = (u * gaussSigProd fs) * (gaussConj u * gaussConj (gaussPrimaryUnit (pr.1 ^ a * pr.2 ^ b))) := by rw [hd.2.2, ← hsig]; ring
        _ = α * (gaussConj u * gaussConj (gaussPrimaryUnit (pr.1 ^ a * pr.2 ^ b))) := by rw [← hα_fac]
    · intro a _; rw [heckePsi_primaryPart k (mul_ne_zero (pow_ne_zero a hπ₁_ne) (pow_ne_zero (e - a) hπ₂_ne)), heckePsi_mul k (pow_ne_zero a hπ₁_ne) (pow_ne_zero (e - a) hπ₂_ne), heckePsi_pow k hπ₁_ne a, heckePsi_pow k hπ₂_ne (e - a)]

noncomputable def negLogTerm (c : ℂ) (q : ℕ) (s : ℂ) : ℂ := -Complex.log (1 - c * (q : ℂ) ^ (-s))
noncomputable def negLogTermDeriv (c : ℂ) (q : ℕ) (s : ℂ) : ℂ := -(c * (Real.log (q : ℝ) : ℂ) * (q : ℂ) ^ (-s) / (1 - c * (q : ℂ) ^ (-s)))

lemma negLogTerm_props {c : ℂ} (hc : ‖c‖ = 1) {q : ℕ} (hq : 2 ≤ q) {s : ℂ} (hs : 1 < s.re) :
    ‖c * (q : ℂ) ^ (-s)‖ = (q : ℝ) ^ (-s.re) ∧ ‖c * (q : ℂ) ^ (-s)‖ < 1 ∧ 1 - c * (q : ℂ) ^ (-s) ≠ 0 ∧
    HasSum (fun m : ℕ => (c * (q : ℂ) ^ (-s)) ^ (m + 1) / ((m + 1 : ℕ) : ℂ)) (negLogTerm c q s) ∧ HasDerivAt (negLogTerm c q) (negLogTermDeriv c q s) s ∧
    HasSum (fun m : ℕ => (Real.log (q : ℝ) : ℂ) * (c * (q : ℂ) ^ (-s)) ^ (m + 1)) (-negLogTermDeriv c q s) ∧
    (∀ {s₀ : ℝ}, 1 < s₀ → s₀ ≤ s.re → ‖negLogTermDeriv c q s‖ ≤ Real.log (q : ℝ) * (q : ℝ) ^ (-s₀) / (1 - (2 : ℝ) ^ (-s₀))) := by
  have hq_pos : 0 < q := by linarith
  have hq1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (by linarith : 1 < q)
  have hnorm : ‖c * (q : ℂ) ^ (-s)‖ = (q : ℝ) ^ (-s.re) := by rw [norm_mul, hc, one_mul, Complex.norm_natCast_cpow_of_pos hq_pos, Complex.neg_re]
  have hlt1 : ‖c * (q : ℂ) ^ (-s)‖ < 1 := by rw [hnorm]; exact Real.rpow_lt_one_of_one_lt_of_neg hq1 (by linarith)
  have hne0 : 1 - c * (q : ℂ) ^ (-s) ≠ 0 := fun h0 => by
    have h1eq : c * (q : ℂ) ^ (-s) = 1 := by linear_combination -h0
    rw [h1eq, norm_one] at hlt1; linarith
  have hslit : 1 - c * (q : ℂ) ^ (-s) ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl (by have hre := Complex.re_le_norm (c * (q : ℂ) ^ (-s)); rw [Complex.sub_re, Complex.one_re]; linarith))
  have hderiv : HasDerivAt (negLogTerm c q) (negLogTermDeriv c q s) s := by
    have h1 : HasDerivAt (fun z : ℂ => 1 - c * (q : ℂ) ^ (-z)) (c * (Real.log (q : ℝ) : ℂ) * (q : ℂ) ^ (-s)) s := by
      refine ((hasDerivAt_const s (1 : ℂ)).sub (((hasDerivAt_id s).neg.const_cpow (Or.inl (Nat.cast_ne_zero.mpr hq_pos.ne'))).const_mul c)).congr_deriv ?_
      rw [show Complex.log (q : ℂ) = (Real.log (q : ℝ) : ℂ) from by rw [show (q : ℂ) = ((q : ℝ) : ℂ) from rfl, ← Complex.ofReal_log (Nat.cast_nonneg q)]]
      simp only [Pi.neg_apply, id_eq]; ring
    exact ((h1.clog hslit).neg).congr_deriv (by unfold negLogTermDeriv; ring)
  have hgeom : HasSum (fun m : ℕ => (Real.log (q : ℝ) : ℂ) * (c * (q : ℂ) ^ (-s)) ^ (m + 1)) (-negLogTermDeriv c q s) := by
    convert ((hasSum_geometric_of_norm_lt_one hlt1).mul_left (c * (Real.log (q : ℝ) : ℂ) * (q : ℂ) ^ (-s))) using 1 <;> [ (ext m; rw [pow_succ]; ring); (unfold negLogTermDeriv; rw [neg_neg, div_eq_mul_inv]) ]
  refine ⟨hnorm, hlt1, hne0, ?_, hderiv, hgeom, fun {s₀} hs₀ hle => ?_⟩
  · unfold negLogTerm; convert Complex.hasSum_taylorSeries_neg_log' hlt1 using 1; ext m; push_cast; rfl
  have h2_lt : (2 : ℝ) ^ (-s₀) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hden : 1 - (2 : ℝ) ^ (-s₀) ≤ ‖1 - c * (q : ℂ) ^ (-s)‖ := by
    have htri := norm_sub_norm_le (1 : ℂ) (c * (q : ℂ) ^ (-s)); rw [norm_one, hnorm] at htri
    have hqs : (q : ℝ) ^ (-s.re) ≤ (2 : ℝ) ^ (-s₀) :=
      (Real.rpow_le_rpow_of_exponent_le hq1.le (by linarith : -s.re ≤ -s₀)).trans (Real.rpow_le_rpow_of_nonpos (by norm_num : (0 : ℝ) < 2) (by exact_mod_cast hq) (by linarith : -s₀ ≤ 0))
    linarith
  unfold negLogTermDeriv; rw [norm_neg, norm_div, norm_mul, norm_mul, hc, one_mul, Complex.norm_real, Real.norm_of_nonneg (Real.log_nonneg hq1.le), Complex.norm_natCast_cpow_of_pos hq_pos, Complex.neg_re]
  exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hq1.le (by linarith)) (Real.log_nonneg hq1.le)) (by linarith) hden

noncomputable def heckePrimeFactors (k : ℕ) (p : Nat.Primes) : List (ℂ × ℕ) :=
  if p.1 = 2 then [(heckePsi k ⟨1, 1⟩, 2)] else if hp1 : p.1 % 4 = 1 then let pr := splitPrimePair p.1 p.2 hp1; [(heckePsi k pr.1, p.1), (heckePsi k pr.2, p.1)] else [(1, p.1 ^ 2)]
noncomputable def heckeLogTerm (k : ℕ) (p : Nat.Primes) (s : ℂ) : ℂ := ((heckePrimeFactors k p).map fun cq => negLogTerm cq.1 cq.2 s).sum
noncomputable def heckeLogTermDeriv (k : ℕ) (p : Nat.Primes) (s : ℂ) : ℂ := ((heckePrimeFactors k p).map fun cq => negLogTermDeriv cq.1 cq.2 s).sum

private lemma prime_mod4_trichotomy (p : Nat.Primes) : p.1 = 2 ∨ p.1 % 4 = 1 ∨ p.1 % 4 = 3 := by
  rcases p.2.eq_two_or_odd with hp2 | hodd; · exact Or.inl hp2
  · have hlt := Nat.mod_lt p.1 (by norm_num : 0 < 4)
    have h12 : p.1 % 2 = (p.1 % 4) % 2 := by conv_lhs => rw [← Nat.div_add_mod p.1 4, show 4 * (p.1 / 4) + p.1 % 4 = p.1 % 4 + 2 * (2 * (p.1 / 4)) by ring, Nat.add_mul_mod_self_left]
    rw [hodd] at h12; match hm : p.1 % 4 with | 0 => rw [hm] at h12; norm_num at h12 | 1 => exact Or.inr (Or.inl rfl) | 2 => rw [hm] at h12; norm_num at h12 | 3 => exact Or.inr (Or.inr rfl) | k + 4 => rw [hm] at hlt; linarith

lemma heckePrimeFactors_specs (k : ℕ) (p : Nat.Primes) :
    (heckePrimeFactors k p).length ≤ 2 ∧ (∀ cq ∈ heckePrimeFactors k p, ‖cq.1‖ = 1 ∧ 2 ≤ cq.2 ∧ p.1 ≤ cq.2 ∧ cq.2 ≤ p.1 ^ 2) ∧
    heckePrimeFactors (2 * k) p = (heckePrimeFactors k p).map (fun cq => (cq.1 ^ 2, cq.2)) ∧ heckePrimeFactors 0 p = (heckePrimeFactors k p).map (fun cq => (1, cq.2)) := by
  have h11 : (⟨1, 1⟩ : GaussInt) ≠ 0 := fun h0 => by have := congrArg GaussInt.re h0; norm_num at this
  have hpsi0 : ∀ α : GaussInt, heckePsi 0 α = 1 := fun α => by unfold heckePsi; simp
  unfold heckePrimeFactors; rcases prime_mod4_trichotomy p with hp2 | hp1 | hp3
  · simp [hp2, heckePsi_norm h11, heckePsi_sq, hpsi0]
  · have hne2 : p.1 ≠ 2 := fun h => by rw [h] at hp1; norm_num at hp1
    have hsp := splitPrimePair_spec p.2 hp1
    simp only [hne2, ↓reduceIte, hp1, ↓reduceDIte, List.length_cons, List.length_nil, Nat.reduceAdd, List.mem_cons, List.not_mem_nil, or_false, List.map_cons, List.map_nil]
    refine ⟨by norm_num, ?_, ?_, ?_⟩
    · rintro cq (rfl | rfl) <;> [exact ⟨heckePsi_norm (q1_ne_zero hsp.1.1), p.2.two_le, le_rfl, by nlinarith [p.2.two_le]⟩; exact ⟨heckePsi_norm (q1_ne_zero hsp.2.1.1), p.2.two_le, le_rfl, by nlinarith [p.2.two_le]⟩]
    · simp only [heckePsi_sq]
    · simp only [hpsi0]
  · have hne2 : p.1 ≠ 2 := fun h => by rw [h] at hp3; norm_num at hp3
    have hne1 : ¬ p.1 % 4 = 1 := fun h => by rw [h] at hp3; norm_num at hp3
    simp only [hne2, ↓reduceIte, hne1, ↓reduceDIte, List.length_cons, List.length_nil, Nat.reduceAdd, List.mem_singleton, List.map_cons, List.map_nil, one_pow]
    exact ⟨by norm_num, fun cq h => by rw [h]; exact ⟨norm_one, by nlinarith [p.2.two_le], by nlinarith [p.2.two_le], le_rfl⟩, trivial, trivial⟩

lemma list_map_norm_sum_le {α : Type*} (l : List α) (f : α → ℂ) (B : ℝ) (hB : ∀ x ∈ l, ‖f x‖ ≤ B) : ‖(l.map f).sum‖ ≤ (l.length : ℝ) * B := by
  induction l with | nil => simp | cons x xs ih => simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]; exact (norm_add_le _ _).trans (by linarith [hB x List.mem_cons_self, ih fun y hy => hB y (List.mem_cons_of_mem _ hy)])

lemma heckeLogTerm_summable {k : ℕ} {s : ℂ} (hs : 1 < s.re) : Summable (fun p : Nat.Primes => heckeLogTerm k p s) := by
  have h2_lt : (2 : ℝ) ^ (-s.re) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hlog_bd : ∀ {c : ℂ} (hc : ‖c‖ = 1) {q : ℕ} (hq : 2 ≤ q), ‖negLogTerm c q s‖ ≤ (q : ℝ) ^ (-s.re) / (1 - (2 : ℝ) ^ (-s.re)) := fun {c} hc {q} hq => by
    obtain ⟨hnorm, hlt1, _, hhas, _, _, _⟩ := negLogTerm_props hc hq hs
    have hgeom : HasSum (fun m : ℕ => ((q : ℝ) ^ (-s.re)) ^ (m + 1)) ((q : ℝ) ^ (-s.re) / (1 - (q : ℝ) ^ (-s.re))) := by convert (hasSum_geometric_of_lt_one (Real.rpow_nonneg (Nat.cast_nonneg q) _) (hnorm ▸ hlt1)).mul_left ((q : ℝ) ^ (-s.re)) using 1 <;> [ (ext m; rw [pow_succ]; ring); rw [div_eq_mul_inv] ]
    have hsm : Summable (fun m : ℕ => ‖(c * (q : ℂ) ^ (-s)) ^ (m + 1) / ((m + 1 : ℕ) : ℂ)‖) := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => by rw [norm_div, norm_pow, hnorm, Complex.norm_natCast]; exact div_le_self (pow_nonneg (Real.rpow_nonneg (Nat.cast_nonneg q) _) _) (by exact_mod_cast Nat.succ_pos m)) hgeom.summable
    have hle := (norm_tsum_le_tsum_norm hsm).trans (Summable.tsum_le_tsum (fun m => by rw [norm_div, norm_pow, hnorm, Complex.norm_natCast]; exact div_le_self (pow_nonneg (Real.rpow_nonneg (Nat.cast_nonneg q) _) _) (by exact_mod_cast Nat.succ_pos m)) hsm hgeom.summable)
    rw [hhas.tsum_eq, hgeom.tsum_eq] at hle; exact hle.trans (div_le_div_of_nonneg_left (Real.rpow_nonneg (Nat.cast_nonneg q) _) (by linarith) (by linarith [Real.rpow_le_rpow_of_nonpos (by norm_num : (0 : ℝ) < 2) (by exact_mod_cast hq : (2 : ℝ) ≤ q) (by linarith : -s.re ≤ 0)]))
  have hmaj : Summable (fun p : Nat.Primes => (2 : ℝ) * (p.1 : ℝ) ^ (-s.re) / (1 - (2 : ℝ) ^ (-s.re))) :=
    ((((Real.summable_nat_rpow_inv.mpr hs).subtype Nat.Prime).congr fun p => by dsimp only [Function.comp_def]; rw [Real.rpow_neg (Nat.cast_nonneg p.1)]).mul_left 2).div_const (1 - (2 : ℝ) ^ (-s.re))
  refine (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun p => ?_) hmaj).of_norm
  obtain ⟨hlen, hmem, _⟩ := heckePrimeFactors_specs k p; have hlenR : ((heckePrimeFactors k p).length : ℝ) ≤ 2 := by exact_mod_cast hlen
  refine (list_map_norm_sum_le _ _ ((p.1 : ℝ) ^ (-s.re) / (1 - (2 : ℝ) ^ (-s.re))) fun cq hcq => ?_).trans ((mul_le_mul_of_nonneg_right hlenR (by positivity)).trans_eq (by ring))
  obtain ⟨hc1, hq2, hpq, _⟩ := hmem cq hcq; exact (hlog_bd hc1 hq2).trans (div_le_div_of_nonneg_right (Real.rpow_le_rpow_of_nonpos (by exact_mod_cast p.2.pos) (by exact_mod_cast hpq) (by linarith)) (by linarith))

private lemma nat_pow_cpow (q e : ℕ) (z : ℂ) : ((q ^ e : ℕ) : ℂ) ^ z = ((q : ℂ) ^ z) ^ e := by
  induction e with
  | zero => simp
  | succ j ih =>
      rw [pow_succ, Nat.cast_mul, show ((q ^ j : ℕ) : ℂ) = (((q ^ j : ℕ) : ℝ) : ℂ) from rfl,
        Complex.ofReal_mul_cpow (Nat.cast_nonneg _), show (((q ^ j : ℕ) : ℝ) : ℂ) = ((q ^ j : ℕ) : ℂ) from rfl, ih, pow_succ]

lemma heckeLFunction_eq_exp_tsum_of_one_lt_re (k : ℕ) {s : ℂ} (hs : 1 < s.re) : heckeLFunction k s = Complex.exp (∑' p : Nat.Primes, heckeLogTerm k p s) := by
  have hL := heckeLFunction_eq_tsum_of_one_lt_re k hs
  have hf_mul : ∀ {m n : ℕ}, Nat.Coprime m n → LSeries.term (heckeCoeffC k) s (m * n) = LSeries.term (heckeCoeffC k) s m * LSeries.term (heckeCoeffC k) s n := fun {m n} hcop => by
    rcases eq_or_ne m 0 with rfl | hm
    · simp [LSeries.term_zero]
    · rcases eq_or_ne n 0 with rfl | hn
      · simp [LSeries.term_zero]
      · rw [LSeries.term_of_ne_zero (mul_ne_zero hm hn), LSeries.term_of_ne_zero hm, LSeries.term_of_ne_zero hn, heckeCoeffC_coprime_mul k hcop, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, ← Complex.cpow_neg, ← Complex.cpow_neg, ← Complex.cpow_neg, Nat.cast_mul, show (m : ℂ) = ((m : ℝ) : ℂ) by rfl, Complex.ofReal_mul_cpow (Nat.cast_nonneg m)]; ring
  have hf1 : LSeries.term (heckeCoeffC k) s 1 = 1 := by
    rw [LSeries.term_of_ne_zero one_ne_zero]; simp only [Nat.cast_one, Complex.one_cpow, div_one]; unfold heckeCoeffC
    rw [ite_eq_right one_ne_zero, show q1NormFinset 1 = {1} by
      ext α; rw [Finset.mem_singleton, mem_q1NormFinset_iff]
      exact ⟨fun ⟨⟨hre, him⟩, hns⟩ => by
        unfold gaussNormSq at hns; simp only [Nat.cast_one] at hns
        have hr1 : (1 : ℤ) ≤ α.re := Int.add_one_le_of_lt hre
        exact GaussInt.ext (by change α.re = 1; nlinarith [mul_self_nonneg α.im]) (by change α.im = 0; nlinarith [mul_self_nonneg α.im]),
        fun h => h ▸ ⟨⟨by norm_num, by norm_num⟩, by simp [gaussNormSq]⟩⟩, Finset.sum_singleton, heckePsi_unit (by simp [gaussNormSq])]
  have hep := EulerProduct.eulerProduct_hasProd hf1 hf_mul hL.1.norm (by simp); rw [← LSeries, ← hL.2.1] at hep
  have h11 : (⟨1, 1⟩ : GaussInt) ≠ 0 := fun h0 => by have := congrArg GaussInt.re h0; norm_num at this
  have hexp_fac : ∀ p : Nat.Primes, ∑' e : ℕ, LSeries.term (heckeCoeffC k) s (p.1 ^ e) = Complex.exp (heckeLogTerm k p s) := fun p => by
    have hterm_e : ∀ e : ℕ, LSeries.term (heckeCoeffC k) s (p.1 ^ e) = heckeCoeffC k (p.1 ^ e) * ((p.1 : ℂ) ^ (-s)) ^ e := fun e => by
      rw [LSeries.term_of_ne_zero (pow_ne_zero e p.2.ne_zero), div_eq_mul_inv, ← Complex.cpow_neg, nat_pow_cpow p.1 e (-s)]
    simp_rw [hterm_e]; unfold heckeLogTerm heckePrimeFactors; rcases prime_mod4_trichotomy p with hp2 | hp1 | hp3
    · rw [ite_eq_left hp2]; obtain ⟨_, hlt1, hne0, _, _, _, _⟩ := negLogTerm_props (heckePsi_norm h11) le_rfl hs
      simp_rw [hp2, (heckeCoeffC_prime_pow k p _).1 hp2, ← mul_pow]
      rw [tsum_geometric_of_norm_lt_one hlt1, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, negLogTerm, Complex.exp_neg, Complex.exp_log hne0]
    · have hne2 : p.1 ≠ 2 := fun h => by rw [h] at hp1; norm_num at hp1
      rw [ite_eq_right hne2, dite_eq_left hp1, List.map_cons, List.map_cons, List.map_nil, List.sum_cons, List.sum_cons, List.sum_nil, add_zero]
      have hsp := splitPrimePair_spec p.2 hp1
      obtain ⟨_, hlt1, hne1, _, _, _, _⟩ := negLogTerm_props (heckePsi_norm (q1_ne_zero hsp.1.1)) p.2.two_le hs
      obtain ⟨_, hlt2, hne2', _, _, _, _⟩ := negLogTerm_props (heckePsi_norm (q1_ne_zero hsp.2.1.1)) p.2.two_le hs
      have hsm1 : Summable (fun a : ℕ => ‖(heckePsi k (splitPrimePair p.1 p.2 hp1).1 * (p.1 : ℂ) ^ (-s)) ^ a‖) :=
        (summable_geometric_of_lt_one (norm_nonneg _) hlt1).congr fun a => (norm_pow _ a).symm
      have hsm2 : Summable (fun b : ℕ => ‖(heckePsi k (splitPrimePair p.1 p.2 hp1).2 * (p.1 : ℂ) ^ (-s)) ^ b‖) :=
        (summable_geometric_of_lt_one (norm_nonneg _) hlt2).congr fun b => (norm_pow _ b).symm
      have hmul := tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hsm1 hsm2
      rw [tsum_geometric_of_norm_lt_one hlt1, tsum_geometric_of_norm_lt_one hlt2] at hmul
      have hsum_e : (∑' e : ℕ, heckeCoeffC k (p.1 ^ e) * ((p.1 : ℂ) ^ (-s)) ^ e) =
          ∑' e : ℕ, ∑ a ∈ Finset.range (e + 1),
            (heckePsi k (splitPrimePair p.1 p.2 hp1).1 * (p.1 : ℂ) ^ (-s)) ^ a *
              (heckePsi k (splitPrimePair p.1 p.2 hp1).2 * (p.1 : ℂ) ^ (-s)) ^ (e - a) := by
        refine tsum_congr fun e => ?_
        rw [(heckeCoeffC_prime_pow k p e).2.2 hp1, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a ha => ?_
        rw [mul_pow, mul_pow]
        conv_lhs => rhs; rw [← Nat.add_sub_cancel' (Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)), pow_add]
        ring
      rw [hsum_e, ← hmul]; dsimp only; unfold negLogTerm
      rw [Complex.exp_add, Complex.exp_neg, Complex.exp_neg, Complex.exp_log hne1, Complex.exp_log hne2']
    · have hne2 : p.1 ≠ 2 := fun h => by rw [h] at hp3; norm_num at hp3
      have hne1 : ¬ p.1 % 4 = 1 := fun h => by rw [h] at hp3; norm_num at hp3
      rw [ite_eq_right hne2, dite_eq_right hne1, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      obtain ⟨_, hlt_sq, hne_sq, _, _, _, _⟩ := negLogTerm_props (norm_one : ‖(1 : ℂ)‖ = 1) (q := p.1 ^ 2) (by nlinarith [p.2.two_le]) hs
      have hsq_eq : (1 : ℂ) * ((p.1 ^ 2 : ℕ) : ℂ) ^ (-s) = ((p.1 : ℂ) ^ (-s)) ^ 2 := by rw [one_mul, nat_pow_cpow]
      have hinj : (∑' e : ℕ, heckeCoeffC k (p.1 ^ e) * ((p.1 : ℂ) ^ (-s)) ^ e) = ∑' j : ℕ, ((1 : ℂ) * ((p.1 ^ 2 : ℕ) : ℂ) ^ (-s)) ^ j := by
        refine ((Function.Injective.tsum_eq (f := fun e => heckeCoeffC k (p.1 ^ e) * ((p.1 : ℂ) ^ (-s)) ^ e) (g := fun j : ℕ => 2 * j) (mul_right_injective₀ two_ne_zero) ?_).symm).trans (tsum_congr fun j => ?_)
        · intro e he
          have hne0 : heckeCoeffC k (p.1 ^ e) * ((p.1 : ℂ) ^ (-s)) ^ e ≠ 0 := he
          have hev : e % 2 = 0 := by
            by_contra hodd
            rw [(heckeCoeffC_prime_pow k p e).2.1 hp3, ite_eq_right hodd, zero_mul] at hne0
            exact hne0 rfl
          exact ⟨e / 2, Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hev)⟩
        · rw [(heckeCoeffC_prime_pow k p (2 * j)).2.1 hp3, ite_eq_left (by simp), one_mul, hsq_eq, pow_mul]
      rw [hinj]; dsimp only; rw [tsum_geometric_of_norm_lt_one hlt_sq, negLogTerm, Complex.exp_neg, Complex.exp_log hne_sq]
  have H1 := hep.tprod_eq
  have H2 := (heckeLogTerm_summable (k := k) hs).hasSum.cexp.tprod_eq
  rw [show (Complex.exp ∘ fun p : Nat.Primes => heckeLogTerm k p s) = fun p : Nat.Primes => ∑' e : ℕ, LSeries.term (heckeCoeffC k) s (p.1 ^ e) from funext fun p => (hexp_fac p).symm] at H2
  exact H1.symm.trans H2

lemma zetaQi_eq_exp_tsum_of_one_lt_re {s : ℂ} (hs : 1 < s.re) : zetaQi s = Complex.exp (∑' p : Nat.Primes, heckeLogTerm 0 p s) := by
  let f1 : ℕ →*₀ ℂ := {
    toFun := fun n => if n = 0 then 0 else (n : ℂ) ^ (-s)
    map_zero' := ite_eq_left rfl
    map_one' := by simp
    map_mul' := fun m n => by
      rcases eq_or_ne m 0 with rfl | hm
      · simp
      · rcases eq_or_ne n 0 with rfl | hn
        · simp
        · rw [ite_eq_right (mul_ne_zero hm hn), ite_eq_right hm, ite_eq_right hn, Nat.cast_mul, show (m : ℂ) = ((m : ℝ) : ℂ) by rfl, Complex.ofReal_mul_cpow (Nat.cast_nonneg m)]
  }
  let f4 : ℕ →*₀ ℂ := {
    toFun := fun n => if n = 0 then 0 else char4C (n : ZMod 4) * (n : ℂ) ^ (-s)
    map_zero' := ite_eq_left rfl
    map_one' := by simp
    map_mul' := fun m n => by
      rcases eq_or_ne m 0 with rfl | hm
      · simp
      · rcases eq_or_ne n 0 with rfl | hn
        · simp
        · rw [ite_eq_right (mul_ne_zero hm hn), ite_eq_right hm, ite_eq_right hn, Nat.cast_mul, Nat.cast_mul, map_mul, show (m : ℂ) = ((m : ℝ) : ℂ) by rfl, Complex.ofReal_mul_cpow (Nat.cast_nonneg m)]; ring
  }
  have hs1 : Summable (fun n : ℕ => ‖f1 n‖) := (Real.summable_nat_rpow_inv.mpr hs).of_nonneg_of_le (fun _ => norm_nonneg _) fun n => by
    rcases eq_or_ne n 0 with rfl | hn
    · simp [f1]; positivity
    · simp [f1, hn, Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn), Real.rpow_neg (Nat.cast_nonneg n)]
  have hs4 : Summable (fun n : ℕ => ‖f4 n‖) := hs1.of_nonneg_of_le (fun _ => norm_nonneg _) fun n => by
    rcases eq_or_ne n 0 with rfl | hn
    · simp [f4]
    · exact (by simp [f4, f1, hn] : ‖f4 n‖ = ‖char4C (n : ZMod 4)‖ * ‖f1 n‖).trans_le ((mul_le_mul_of_nonneg_right (char4C.norm_le_one _) (norm_nonneg _)).trans_eq (one_mul _))
  have hts1 : ∑' n : ℕ, f1 n = riemannZeta s := by
    rw [← LSeries_one_eq_riemannZeta hs]; unfold LSeries; exact tsum_congr fun n => by
      rcases eq_or_ne n 0 with rfl | hn
      · simp [f1, LSeries.term_zero]
      · simp [f1, hn, div_eq_mul_inv, Complex.cpow_neg]
  have hts4 : ∑' n : ℕ, f4 n = DirichletCharacter.LFunction char4C s := by
    rw [DirichletCharacter.LFunction_eq_LSeries char4C hs]; unfold LSeries; exact tsum_congr fun n => by
      rcases eq_or_ne n 0 with rfl | hn
      · simp [f4, LSeries.term_zero]
      · simp [f4, hn, div_eq_mul_inv, Complex.cpow_neg]
  have hsm1 : Summable (fun p : Nat.Primes => -Complex.log (1 - f1 p.1)) := (hs1.of_norm.clog_one_sub.neg).subtype Nat.Prime
  have hsm4 : Summable (fun p : Nat.Primes => -Complex.log (1 - f4 p.1)) := (hs4.of_norm.clog_one_sub.neg).subtype Nat.Prime
  rw [zetaQi, ← hts1, ← hts4, ← EulerProduct.exp_tsum_primes_log_eq_tsum hs1, ← EulerProduct.exp_tsum_primes_log_eq_tsum hs4, ← Complex.exp_add, ← hsm1.tsum_add hsm4]
  congr 1; refine tsum_congr fun p => ?_; rw [show f1 p.1 = (p.1 : ℂ) ^ (-s) by simp [f1, p.2.ne_zero], show f4 p.1 = char4C (p.1 : ZMod 4) * (p.1 : ℂ) ^ (-s) by simp [f4, p.2.ne_zero]]
  unfold heckeLogTerm heckePrimeFactors; rcases prime_mod4_trichotomy p with hp2 | hp1 | hp3
  · have hc0 : char4C (p.1 : ZMod 4) = 0 := by rw [hp2]; change (ZMod.χ₄ (2 : ℕ) : ℂ) = 0; rw [ZMod.χ₄_nat_eq_if_mod_four 2]; simp
    have hpsi0 : heckePsi 0 ⟨1, 1⟩ = 1 := by unfold heckePsi; simp
    rw [ite_eq_left hp2, hc0, zero_mul, sub_zero, Complex.log_one, neg_zero, add_zero, hpsi0, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, negLogTerm, hp2]; simp
  · have hc1 : char4C (p.1 : ZMod 4) = 1 := by change (ZMod.χ₄ (p.1 : ℕ) : ℂ) = 1; rw [ZMod.χ₄_nat_one_mod_four hp1]; simp
    have hne2 : p.1 ≠ 2 := fun h => by rw [h] at hp1; norm_num at hp1
    have hpsi0 : ∀ α : GaussInt, heckePsi 0 α = 1 := fun α => by unfold heckePsi; simp
    rw [ite_eq_right hne2, dite_eq_left hp1, hc1, one_mul, List.map_cons, List.map_cons, List.map_nil, List.sum_cons, List.sum_cons, List.sum_nil, add_zero, hpsi0, hpsi0, negLogTerm]; simp only [one_mul]
  · have hcm1 : char4C (p.1 : ZMod 4) = -1 := by change (ZMod.χ₄ (p.1 : ℕ) : ℂ) = -1; rw [ZMod.χ₄_nat_three_mod_four hp3]; simp
    have hne2 : p.1 ≠ 2 := fun h => by rw [h] at hp3; norm_num at hp3
    have hne1 : ¬ p.1 % 4 = 1 := fun h => by rw [h] at hp3; norm_num at hp3
    rw [ite_eq_right hne2, dite_eq_right hne1, hcm1, neg_one_mul, sub_neg_eq_add, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    set x : ℂ := (p.1 : ℂ) ^ (-s)
    have hpos_s := (negLogTerm_props (norm_one : ‖(1 : ℂ)‖ = 1) p.2.two_le hs).2.2.2.1
    have hneg_s := (negLogTerm_props (norm_neg (1 : ℂ) ▸ norm_one : ‖(-1 : ℂ)‖ = 1) p.2.two_le hs).2.2.2.1
    have hsq_s := (negLogTerm_props (norm_one : ‖(1 : ℂ)‖ = 1) (q := p.1 ^ 2) (by nlinarith [p.2.two_le] : 2 ≤ p.1 ^ 2) hs).2.2.2.1
    have hsum_add : HasSum (fun n : ℕ => (x ^ (n + 1) + (-x) ^ (n + 1)) / ((n + 1 : ℕ) : ℂ)) (-Complex.log (1 - x) + -Complex.log (1 + x)) := by
      convert hpos_s.add hneg_s using 1 <;> [ (ext n; simp only [one_mul, neg_one_mul, add_div, x]); (unfold negLogTerm; simp only [one_mul, neg_one_mul, sub_neg_eq_add, x]) ]
    have hinj_odd : HasSum (fun m : ℕ => (x ^ 2) ^ (m + 1) / ((m + 1 : ℕ) : ℂ)) (-Complex.log (1 - x) + -Complex.log (1 + x)) := by
      have hinj_eq := (Function.Injective.hasSum_iff (f := fun n => (x ^ (n + 1) + (-x) ^ (n + 1)) / ((n + 1 : ℕ) : ℂ)) (g := fun m : ℕ => 2 * m + 1) (fun a b h => by linarith) (fun n hn => by
        have hev : Even (n + 1) → n ∈ Set.range (fun m : ℕ => 2 * m + 1) := fun ⟨r, hr⟩ => by
          rcases eq_or_ne r 0 with rfl | hr0
          · simp at hr
          · exact ⟨r - 1, by have hr1 : 1 ≤ r := Nat.one_le_iff_ne_zero.mpr hr0; zify [hr1]; linarith⟩
        have hodd : Odd (n + 1) := (Nat.even_or_odd (n + 1)).resolve_left fun h => hn (hev h)
        rw [neg_pow, hodd.neg_one_pow, neg_one_mul, add_neg_cancel, zero_div])).mpr hsum_add
      refine hinj_eq.congr_fun fun m => ?_
      dsimp only [Function.comp_apply]
      have hpow_even : (-x) ^ (2 * m + 1 + 1) = x ^ (2 * m + 1 + 1) := by
        rw [neg_pow, show 2 * m + 1 + 1 = 2 * (m + 1) by ring, (even_two_mul (m + 1)).neg_one_pow, one_mul]
      rw [hpow_even, ← two_mul, show 2 * m + 1 + 1 = 2 * (m + 1) by ring, pow_mul, show ((2 * (m + 1) : ℕ) : ℂ) = 2 * ((m + 1 : ℕ) : ℂ) by push_cast; ring, mul_div_mul_left _ _ (by norm_num)]
    have hsq_eq : (1 : ℂ) * ((p.1 ^ 2 : ℕ) : ℂ) ^ (-s) = x ^ 2 := by rw [one_mul, nat_pow_cpow]
    have hsq_eq_s : HasSum (fun m : ℕ => (x ^ 2) ^ (m + 1) / ((m + 1 : ℕ) : ℂ)) (negLogTerm 1 (p.1 ^ 2) s) := by simpa only [hsq_eq] using hsq_s
    dsimp only; exact hinj_odd.unique hsq_eq_s

/-- **Dedekind Zeta `ζ_{ℚ(i)}` Bounds on `(1, 2]`:** upper & lower bounds for `ζ`, `ζ_{ℚ(i)}`, and `L(σ, χ₋₄)`. -/
theorem zetaQi_norm_le_and_ge {σ : ℝ} (hσ1 : 1 < σ) (hσ2 : σ ≤ 2) :
    ‖riemannZeta (σ : ℂ)‖ ≤ 3 / (σ - 1) ∧ ‖zetaQi (σ : ℂ)‖ ≤ 12 / (σ - 1) ∧ (σ - 1) / 3 ≤ ‖DirichletCharacter.LFunction char4C (σ : ℂ)‖ := by
  have hs0 : 1 < ((σ : ℂ)).re := by simpa using hσ1
  have hz1 := riemannZeta_norm_le_of_re_pos_ne_one (by linarith : 0 < ((σ : ℂ)).re) (fun h => by have := congrArg Complex.re h; simp at this; linarith)
  have hl1 := LFunction_norm_le_of_re_pos char4C_ne_one (by linarith : 0 < ((σ : ℂ)).re)
  have hsm1 : ‖(σ : ℂ) - 1‖ = σ - 1 := by rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have hsn : ‖(σ : ℂ)‖ = σ := by rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  rw [hsm1, hsn, Complex.ofReal_re, div_self (by linarith)] at hz1; rw [hsn, Complex.ofReal_re, mul_div_cancel_right₀ _ (by linarith : σ ≠ 0)] at hl1
  have hz_le3 : ‖riemannZeta (σ : ℂ)‖ ≤ 3 / (σ - 1) := hz1.trans (by
    have h1_le : 1 ≤ 1 / (σ - 1) := one_le_one_div (by linarith) (by linarith)
    have h3eq : 3 / (σ - 1) = 3 * (1 / (σ - 1)) := by ring
    linarith)
  have hζ_le12 : ‖zetaQi (σ : ℂ)‖ ≤ 12 / (σ - 1) := by rw [zetaQi, norm_mul]; exact (mul_le_mul hz_le3 hl1 (norm_nonneg _) (by positivity)).trans_eq (by norm_num; ring)
  have hζ_ge1 : 1 ≤ ‖zetaQi (σ : ℂ)‖ := by
    rw [zetaQi_eq_exp_tsum_of_one_lt_re hs0, Complex.norm_exp]; refine Real.one_le_exp ?_; rw [← (Complex.hasSum_re (heckeLogTerm_summable hs0).hasSum).tsum_eq]; refine tsum_nonneg fun p => ?_
    rw [show (heckeLogTerm 0 p (σ : ℂ)).re = ((heckePrimeFactors 0 p).map fun cq => (negLogTerm cq.1 cq.2 (σ : ℂ)).re).sum by
      unfold heckeLogTerm; induction (heckePrimeFactors 0 p) with | nil => simp | cons x xs ih => simp only [List.map_cons, List.sum_cons, Complex.add_re] at *; linarith]
    refine List.sum_nonneg fun r hr => ?_; obtain ⟨cq, hcq, rfl⟩ := List.mem_map.mp hr; obtain ⟨_, hq2, _⟩ := (heckePrimeFactors_specs 0 p).2.1 cq hcq
    have hcq1 : cq.1 = 1 := by rw [(heckePrimeFactors_specs 0 p).2.2.2] at hcq; obtain ⟨_, _, hc_eq⟩ := List.mem_map.mp hcq; rw [← hc_eq]
    have hpos : 0 < 1 - (cq.2 : ℝ) ^ (-σ) := sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast (by linarith : 1 < cq.2)) (by linarith))
    rw [hcq1, negLogTerm, one_mul, Complex.neg_re, Complex.log_re,
      show 1 - (cq.2 : ℂ) ^ (-(σ : ℂ)) = ((1 - (cq.2 : ℝ) ^ (-σ) : ℝ) : ℂ) by rw [show (cq.2 : ℂ) = ((cq.2 : ℝ) : ℂ) from rfl, ← Complex.ofReal_neg, ← Complex.ofReal_cpow (Nat.cast_nonneg _)]; push_cast; rfl,
      Complex.norm_real, Real.norm_of_nonneg hpos.le, neg_nonneg]
    exact Real.log_nonpos hpos.le (by linarith [Real.rpow_pos_of_pos (by exact_mod_cast (by linarith : 0 < cq.2) : (0 : ℝ) < cq.2) (-σ)])
  have h1 : 1 ≤ (3 / (σ - 1)) * ‖DirichletCharacter.LFunction char4C (σ : ℂ)‖ := hζ_ge1.trans (by rw [zetaQi, norm_mul]; exact mul_le_mul_of_nonneg_right hz_le3 (norm_nonneg _))
  exact ⟨hz_le3, hζ_le12, (show ((3 / (σ - 1))⁻¹ : ℝ) = (σ - 1) / 3 by rw [inv_div]).symm ▸ (inv_le_iff_one_le_mul₀' (by positivity)).mpr h1⟩

end

end ExactFlickerTheorem.RiemannHypothesis.Research.HeckeAllKEulerProductAndGrowthPrelims
