module

public import ExactSpecies.NativeOmegaV4_QuarterTurnRotor
public import ExactSpecies.PseudoExactSpeciesDefinitions
public import RiemannHypothesis.Research.GaussianSpeciesRSCAndHNFBridge
public import RiemannHypothesis.Research.ImaginaryCoordinateGridAndWaveShearBridge
public import RiemannHypothesis.Research.ImaginaryCubePhaseFTDMAndExactFlickerBridge
public import RiemannHypothesis.Research.ImaginaryLPFGPFOwnershipRulesBridge
public import RiemannHypothesis.Research.ImaginaryPrimePulseGeneratorBridge

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.ImaginaryNativeOmegaAndFlatteningBridge

@[expose] public section

open ExactFlickerTheorem.Topologies.Domains.SignedIntegerDomains ExactFlickerTheorem.Topologies.Domains.ExactExponentDomains_PrimeEx ExactFlickerTheorem.Topologies.Domains.NaturalNumbers
open ExactFlickerTheorem.ExactSpecies.PrimeEX.PrimeExDefinitions (linExp sqExp cbExp local_primeEx_reconstruct_and_exclusivity)
open ExactFlickerTheorem.ExactSpecies.PseudoExactSpeciesDefinitions (PseudoSpecies9 presenceCoarse9Of)
open ExactFlickerTheorem.ExactSpecies.RSC_canonicalDefinitions (IndexedRSC5Tuple)
open ExactFlickerTheorem.ExactSpecies.NativeOmegaV4_QuarterTurnRotor
  (bigOmega5UP bigOmega5UP_mul omegaQuarterTurnRotor triadicIndexedRotor omegaQuarterTurnRotor_normSq_eq_one omegaQuarterTurnRotor_sq_eq_liouville_and_mod4)
open ExactFlickerTheorem.RiemannHypothesis.Research.ImaginaryModularSignatureAndSpeciesBridge ExactFlickerTheorem.RiemannHypothesis.Research.GaussianSpeciesRSCAndHNFBridge ExactFlickerTheorem.RiemannHypothesis.Research.ImaginaryCoordinateGridAndWaveShearBridge ExactFlickerTheorem.RiemannHypothesis.Research.ImaginaryCubePhaseFTDMAndExactFlickerBridge ExactFlickerTheorem.RiemannHypothesis.Research.ImaginaryLPFGPFOwnershipRulesBridge ExactFlickerTheorem.RiemannHypothesis.Research.ImaginaryPrimePulseGeneratorBridge
private lemma list_mem_split {α : Type*} {x : α} : ∀ {l : List α}, x ∈ l → ∃ s t : List α, l = s ++ x :: t
  | y :: xs, h => (List.mem_cons.mp h).elim (fun h => ⟨[], xs, h ▸ rfl⟩) fun hx => let ⟨s, t, hst⟩ := list_mem_split hx; ⟨y :: s, t, hst ▸ rfl⟩
private lemma ring_mul_left_cancel {R : Type*} [CommRing R] [NoZeroDivisors R] {a b c : R} (ha : a ≠ 0) (h : a * b = a * c) : b = c :=
  sub_eq_zero.mp ((eq_zero_or_eq_zero_of_mul_eq_zero (by rw [mul_sub, h, sub_self])).resolve_left ha)
private lemma eDepthExec_zero_of_not_dvd' {n p : ℕ} (hn : 1 ≤ n) (hp : 2 ≤ p) (hnd : ¬ (p ∣ n)) : eDepthExec n p = 0 := by
  have hd := (eDepthExec_spec hn hp).1; cases he : eDepthExec n p with
  | zero => rfl | succ k => rw [he] at hd; exact False.elim (hnd (dvd_trans (dvd_pow_self p (Nat.succ_ne_zero k)) hd))
private lemma eDepthExec_prime_self {p : ℕ} (hp : Nat.Prime p) : eDepthExec p p = 1 := by
  have hs := eDepthExec_spec hp.pos hp.two_le
  have h1 : 1 ≤ eDepthExec p p := by by_contra h0; have hz := Nat.eq_zero_of_not_pos h0; have hn := hs.2; rw [hz, zero_add, pow_one] at hn; exact hn (dvd_refl p)
  have hle : eDepthExec p p ≤ 1 := by by_contra hgt; have h2 : 2 ≤ eDepthExec p p := Nat.succ_le_of_lt (Nat.lt_of_not_ge hgt); have hp2 := hp.two_le; nlinarith [Nat.le_of_dvd hp.pos (dvd_trans (Nat.pow_dvd_pow p h2) hs.1)]
  exact le_antisymm hle h1
private lemma support_prime_eq_singleton {p : ℕ} (hp : Nat.Prime p) : primeDivisorSupport p = {p} := by
  ext q; rw [mem_primeDivisorSupport_iff hp.pos, Finset.mem_singleton]; exact ⟨fun h => (Nat.prime_dvd_prime_iff_eq h.1 hp).mp h.2, fun h => by subst h; exact ⟨hp, dvd_refl q⟩⟩
def weightedPrimeSum (w : ℕ → ℕ) (n : ℕ) : ℕ := ∑ p ∈ primeDivisorSupport n, w p * eDepthExec n p
private lemma weightedPrimeSum_mul (w : ℕ → ℕ) {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    weightedPrimeSum w (m * n) = weightedPrimeSum w m + weightedPrimeSum w n := by
  have hmn : 1 ≤ m * n := Nat.mul_pos hm hn
  have hsub : ∀ {k : ℕ} (hk : 1 ≤ k), primeDivisorSupport k ⊆ primeDivisorSupport (m * n) → ∑ p ∈ primeDivisorSupport (m * n), w p * eDepthExec k p = weightedPrimeSum w k := fun hk hs => by
    symm; refine Finset.sum_subset hs fun p hp hnot => ?_; have hpr := ((mem_primeDivisorSupport_iff hmn).mp hp).1
    rw [eDepthExec_zero_of_not_dvd' hk hpr.two_le fun hd => hnot ((mem_primeDivisorSupport_iff hk).mpr ⟨hpr, hd⟩), mul_zero]
  unfold weightedPrimeSum; rw [Finset.sum_congr rfl (fun p hp => by rw [eDepthExec_mul hm hn ((mem_primeDivisorSupport_iff hmn).mp hp).1, mul_add]), Finset.sum_add_distrib,
    hsub hm (fun p hp => (mem_primeDivisorSupport_iff hmn).mpr ⟨((mem_primeDivisorSupport_iff hm).mp hp).1, dvd_mul_of_dvd_left ((mem_primeDivisorSupport_iff hm).mp hp).2 n⟩),
    hsub hn (fun p hp => (mem_primeDivisorSupport_iff hmn).mpr ⟨((mem_primeDivisorSupport_iff hn).mp hp).1, dvd_mul_of_dvd_right ((mem_primeDivisorSupport_iff hn).mp hp).2 m⟩)]; rfl
private lemma ring_dvd_prime_sq_eq_prime {R : Type*} [CommRing R] (normSq : R → ℤ) (hns_mul : ∀ a b : R, normSq (a * b) = normSq a * normSq b)
    (_hns_nn : ∀ a : R, 0 ≤ normSq a) {p : ℕ} (hp : Nat.Prime p) {δ c_p : R} (hcp : normSq c_p = (p : ℤ) * (p : ℤ))
    (hδ2 : 2 ≤ normSq δ) (hsq : normSq δ * normSq δ ≤ (p : ℤ) * (p : ℤ)) (hdvd : δ ∣ c_p) : normSq δ = (p : ℤ) := by
  rcases hdvd with ⟨γ, hγ⟩; have hmul : (p : ℤ) * (p : ℤ) = normSq δ * normSq γ := by rw [← hcp, hγ, hns_mul]
  set d := (normSq δ).toNat; have hd2 : 2 ≤ d := by exact_mod_cast (by rwa [Int.toNat_of_nonneg (by linarith)] : 2 ≤ (d : ℤ))
  have hd_le : d ≤ p := by have : d * d ≤ p * p := by rw [← Int.ofNat_le, Nat.cast_mul, Int.toNat_of_nonneg (by linarith)]; exact hsq
                           nlinarith
  have hd_dvd : d ∣ p * p := Int.ofNat_dvd.mp (by dsimp only [d]; rw [Int.toNat_of_nonneg (by linarith)]; exact ⟨normSq γ, by push_cast; exact hmul⟩)
  have hm := Nat.minFac_prime (by linarith : d ≠ 1)
  have hdp : d = p := le_antisymm hd_le (((hp.eq_one_or_self_of_dvd d.minFac ((hm.dvd_mul.mp (dvd_trans (Nat.minFac_dvd d) hd_dvd)).elim id id)).resolve_left hm.ne_one) ▸ Nat.minFac_le (by linarith))
  rw [← Int.toNat_of_nonneg (by linarith : 0 ≤ normSq δ)]; exact congrArg Nat.cast hdp
private lemma ringPrime_of_normSq_prime {R : Type*} [CommRing R] (normSq : R → ℤ) (IsPrim IsPr : R → Prop)
    (hns_mul : ∀ a b : R, normSq (a * b) = normSq a * normSq b) (hns_nn : ∀ a : R, 0 ≤ normSq a)
    (hcut : ∀ {α}, IsPrim α → 2 ≤ normSq α → (IsPr α ↔ ∀ δ, IsPrim δ → 2 ≤ normSq δ → normSq δ * normSq δ ≤ normSq α → ¬ (δ ∣ α)))
    {π : R} (hπP : IsPrim π) {p : ℕ} (hp : Nat.Prime p) (hns : normSq π = (p : ℤ)) : IsPr π := by
  rw [hcut hπP (by rw [hns]; exact_mod_cast hp.two_le)]; intro δ _ hδ2 hsq ⟨γ, hγ⟩; have hmul : (p : ℤ) = normSq δ * normSq γ := by rw [← hns, hγ, hns_mul]
  rcases hp.eq_one_or_self_of_dvd _ ⟨(normSq γ).toNat, by rw [← Int.ofNat_inj, Nat.cast_mul, Int.toNat_of_nonneg (hns_nn δ), Int.toNat_of_nonneg (hns_nn γ), ← hmul]⟩ with h1 | hp_eq
  · linarith [show normSq δ = 1 by rw [← Int.toNat_of_nonneg (hns_nn δ), h1]; rfl]
  · have hδ_eq : normSq δ = (p : ℤ) := by rw [← Int.toNat_of_nonneg (hns_nn δ), hp_eq]
    have hp2 : (2 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp.two_le
    rw [hns, hδ_eq] at hsq; nlinarith
private lemma ring_primeList_length_unique {R : Type*} [CommRing R] [NoZeroDivisors R] (normSq : R → ℤ) (hns_mul : ∀ a b : R, normSq (a * b) = normSq a * normSq b)
    (hns_one : normSq 1 = 1) (hns_zero : normSq 0 = 0) (hns_pos : ∀ a : R, 0 < normSq a ↔ a ≠ 0) (IsPrime : R → Prop) (hpr_2 : ∀ π, IsPrime π → 2 ≤ normSq π)
    (hpr_dvd_mul : ∀ π a b : R, IsPrime π → π ∣ a * b → π ∣ a ∨ π ∣ b) (hpr_eq : ∀ π q : R, IsPrime π → IsPrime q → π ∣ q → π = q)
    (conjFn : R → R) (hconj : ∀ u : R, normSq u = 1 → u * conjFn u = 1) :
    ∀ (ps₁ ps₂ : List R) (u₁ u₂ : R), normSq u₁ = 1 → normSq u₂ = 1 → (∀ π ∈ ps₁, IsPrime π) → (∀ π ∈ ps₂, IsPrime π) → u₁ * ps₁.prod = u₂ * ps₂.prod → ps₁.length = ps₂.length := by
  intro ps₁; induction ps₁ with
  | nil => intro ps₂ u₁ u₂ hu₁ hu₂ _ hs2 heq; cases ps₂ with
    | nil => rfl
    | cons π₂ r₂ => exfalso; have h1 : normSq (u₂ * (π₂ :: r₂).prod) = 1 := by rw [← heq, hns_mul, hu₁, List.prod_nil, hns_one, mul_one]
                    rw [List.prod_cons, hns_mul, hu₂, one_mul, hns_mul] at h1; have hπ₂ := hpr_2 π₂ (hs2 π₂ List.mem_cons_self)
                    have hr₂ : 1 ≤ normSq r₂.prod := Int.add_one_le_of_lt ((hns_pos _).mpr fun h0 => by rw [h0, hns_zero, mul_zero] at h1; linarith)
                    nlinarith
  | cons π₁ r₁ ih =>
    intro ps₂ u₁ u₂ hu₁ hu₂ hs1 hs2 heq; have hπ₁ := hs1 π₁ List.mem_cons_self; have hπ₁_ne : π₁ ≠ 0 := (hns_pos π₁).mp (by linarith [hpr_2 π₁ hπ₁])
    have hdvd : π₁ ∣ ps₂.prod := ⟨conjFn u₂ * u₁ * r₁.prod, by
      rw [show ps₂.prod = conjFn u₂ * (u₂ * ps₂.prod) by rw [← mul_assoc, mul_comm (conjFn u₂) u₂, hconj u₂ hu₂, one_mul], ← heq]
      simp only [List.prod_cons]; ring⟩
    have hfind : ∀ ls : List R, (∀ q ∈ ls, IsPrime q) → π₁ ∣ ls.prod → ∃ q ∈ ls, π₁ = q := by
      intro ls; induction ls with
      | nil => intro _ hd; exfalso; obtain ⟨k, hk⟩ := hd; have h := congrArg normSq hk; rw [List.prod_nil, hns_one, hns_mul] at h; linarith [hpr_2 π₁ hπ₁, Int.le_of_dvd one_pos ⟨normSq k, h⟩]
      | cons q rq ihr => intro hls hd; rw [List.prod_cons] at hd; exact (hpr_dvd_mul π₁ q rq.prod hπ₁ hd).elim (fun h1 => ⟨q, List.mem_cons_self, hpr_eq π₁ q hπ₁ (hls q List.mem_cons_self) h1⟩) (fun h2 => let ⟨q', hq', he⟩ := ihr (fun x hx => hls x (List.mem_cons_of_mem q hx)) h2; ⟨q', List.mem_cons_of_mem q hq', he⟩)
    obtain ⟨q, hqm, rfl⟩ := hfind ps₂ hs2 hdvd; obtain ⟨s, t, rfl⟩ := list_mem_split hqm
    have hprod_eq : u₁ * (π₁ * r₁.prod) = u₂ * (π₁ * (s ++ t).prod) := by simpa [List.prod_append, List.prod_cons, mul_assoc, mul_left_comm] using heq
    have hlen := ih (s ++ t) u₁ u₂ hu₁ hu₂ (fun x hx => hs1 x (List.mem_cons_of_mem _ hx)) (fun x hx => hs2 x (List.mem_append.mpr ((List.mem_append.mp hx).elim Or.inl fun ht => Or.inr (List.mem_cons_of_mem _ ht)))) (ring_mul_left_cancel hπ₁_ne (by rw [← mul_assoc, mul_comm π₁ u₁, mul_assoc, hprod_eq]; ring))
    simp [List.length_append] at hlen ⊢; linarith

-- SECTION 1: GAUSSIAN NATIVE Ω_G, 1-BIT Q₁ CARRY & COMPLETE ADDITIVITY
@[simp] private lemma iteBool_eq_true (P : Prop) [Decidable P] : (if P then true else false) = true ↔ P := by
  split_ifs with h <;> simp [h]

def gaussPrimaryDivisorList (α : GaussInt) : List GaussInt :=
  let N := (gaussNormSq α).toNat
  ((List.range N).flatMap fun (i : ℕ) =>
    (List.range (N + 1)).map fun (j : ℕ) => (⟨(i : ℤ) + 1, (j : ℤ)⟩ : GaussInt)).filter
      (fun q => if isGaussPrimaryPrime q ∧ q ∣ α then true else false)

private lemma mem_gaussPrimaryDivisorList_iff {α q : GaussInt} (hα : α ≠ 0) :
    q ∈ gaussPrimaryDivisorList α ↔ isGaussPrimaryPrime q ∧ q ∣ α := by
  unfold gaussPrimaryDivisorList
  rw [List.mem_filter]
  constructor
  · rintro ⟨_, h⟩; exact (iteBool_eq_true _).mp h
  · rintro ⟨hq, hqd⟩
    have hle : q.re * q.re + q.im * q.im ≤ gaussNormSq α := by
      rcases hqd with ⟨k, hk⟩; have hk_ne : k ≠ 0 := fun h0 => hα (by rw [hk, h0, mul_zero])
      have hk1 : 1 ≤ gaussNormSq k := (gaussNormSq_pos_iff k).mpr hk_ne
      have hmul := congrArg gaussNormSq hk; rw [gaussNormSq_mul] at hmul; unfold gaussNormSq at hmul hk1 ⊢; nlinarith [hq.2.1]
    refine ⟨?_, (iteBool_eq_true _).mpr ⟨hq, hqd⟩⟩
    rw [List.mem_flatMap]; refine ⟨(q.re - 1).toNat, List.mem_range.mpr ?_, ?_⟩
    · have hr1 : 1 ≤ q.re := Int.add_one_le_of_lt hq.1.1
      have hsq : q.re ≤ q.re * q.re := by nlinarith
      rw [← Int.ofNat_lt, Int.toNat_of_nonneg (by linarith), Int.toNat_of_nonneg (gaussNormSq_nonneg α)]; linarith [mul_self_nonneg q.im]
    · rw [List.mem_map]; refine ⟨q.im.toNat, List.mem_range.mpr ?_, ?_⟩
      · have him_nn : 0 ≤ q.im := hq.1.2
        have hsq : q.im ≤ q.im * q.im := (eq_or_lt_of_le him_nn).elim (fun h0 => by rw [← h0]; norm_num) (fun hp => by have := Int.add_one_le_of_lt hp; nlinarith)
        rw [← Int.ofNat_lt, Int.toNat_of_nonneg him_nn, Nat.cast_add, Nat.cast_one, Int.toNat_of_nonneg (gaussNormSq_nonneg α)]; linarith [mul_self_nonneg q.re]
      · ext <;> [ (dsimp only; rw [Int.toNat_of_nonneg (by linarith [hq.1.1] : 0 ≤ q.re - 1)]; ring); exact Int.toNat_of_nonneg hq.1.2 ]

def gaussMinLexList : GaussInt → List GaussInt → GaussInt
  | m, [] => m
  | m, x :: xs => gaussMinLexList (if gaussLexLT x m then x else m) xs

private lemma gaussMinLexList_spec : ∀ (xs : List GaussInt) (m : GaussInt),
    gaussMinLexList m xs ∈ m :: xs ∧ ∀ q ∈ m :: xs, gaussLexLE (gaussMinLexList m xs) q
  | [], m => ⟨List.mem_cons_self, fun q hq => (List.mem_singleton.mp hq) ▸ Or.inr rfl⟩
  | x :: rest, m => by
    simp only [gaussMinLexList]
    by_cases hxm : gaussLexLT x m
    · rw [ite_eq_left hxm]; obtain ⟨hm, hall⟩ := gaussMinLexList_spec rest x
      refine ⟨(List.mem_cons.mp hm).elim (fun heq => by rw [heq]; exact List.mem_cons_of_mem m List.mem_cons_self) (fun hr => List.mem_cons_of_mem m (List.mem_cons_of_mem x hr)), fun q hq => ?_⟩
      rcases List.mem_cons.mp hq with rfl | hq'
      · exact (hall x List.mem_cons_self).elim (fun h => Or.inl (gaussLexLT_trans h hxm)) (fun h => by rw [h]; exact Or.inl hxm)
      · exact hall q hq'
    · rw [ite_eq_right hxm]; obtain ⟨hm, hall⟩ := gaussMinLexList_spec rest m
      refine ⟨(List.mem_cons.mp hm).elim (fun heq => by rw [heq]; exact List.mem_cons_self) (fun hr => List.mem_cons_of_mem m (List.mem_cons_of_mem x hr)), fun q hq => ?_⟩
      rcases List.mem_cons.mp hq with rfl | hq'; exact hall q List.mem_cons_self
      rcases List.mem_cons.mp hq' with rfl | hq''
      · exact (gaussLexLT_trichotomy q m).elim (fun h => absurd h hxm) (fun h => h.elim (fun heq => heq ▸ hall m List.mem_cons_self) (fun hgt => (hall m List.mem_cons_self).elim (fun h => Or.inl (gaussLexLT_trans h hgt)) (fun h => by rw [h]; exact Or.inl hgt)))
      · exact hall q (List.mem_cons_of_mem m hq'')

def gaussDivExact (α π : GaussInt) : GaussInt :=
  let n := gaussNormSq π; let p := α * gaussConj π; ⟨p.re / n, p.im / n⟩

private lemma gaussDivExact_spec {α π : GaussInt} (hπ : π ≠ 0) (hd : π ∣ α) : α = π * gaussDivExact α π := by
  rcases hd with ⟨q, rfl⟩; have hn : gaussNormSq π ≠ 0 := ((gaussNormSq_pos_iff π).mpr hπ).ne'
  have hmc : π * gaussConj π = ⟨gaussNormSq π, 0⟩ := by ext <;> [simp [gaussConj, gaussNormSq]; (simp [gaussConj]; ring)]
  have hmul : (π * q) * gaussConj π = ⟨q.re * gaussNormSq π, q.im * gaussNormSq π⟩ := by
    rw [mul_comm π q, mul_assoc, hmc]; ext <;> simp
  have hde : gaussDivExact (π * q) π = q := by
    unfold gaussDivExact; rw [hmul]; ext <;> simp [Int.mul_ediv_cancel _ hn]
  rw [hde]

def gaussFactorListFuel : ℕ → GaussInt → List (GaussInt × ℕ)
  | 0, _ => []
  | fuel + 1, α =>
    if gaussNormSq α ≤ 1 then []
    else match gaussPrimaryDivisorList α with
      | [] => []
      | d :: ds =>
        let π := gaussMinLexList d ds
        let β := gaussPrimaryPart (gaussDivExact α π)
        match gaussFactorListFuel fuel β with
        | [] => [(π, 1)]
        | (π', e') :: tl => if π = π' then (π, e' + 1) :: tl else (π, 1) :: (π', e') :: tl

private lemma gaussFactorListFuel_spec : ∀ (fuel : ℕ) (α : GaussInt),
    1 ≤ gaussNormSq α → (gaussNormSq α).toNat ≤ fuel → IsGaussPrimaryFactorization α (gaussFactorListFuel fuel α)
  | 0, α, h1, hle => by exfalso; rw [← Int.ofNat_le, Nat.cast_zero, Int.toNat_of_nonneg (by linarith)] at hle; linarith
  | fuel + 1, α, h1, hle => by
    unfold gaussFactorListFuel; by_cases hle1 : gaussNormSq α ≤ 1
    · rw [ite_eq_left hle1]; exact ⟨List.Pairwise.nil, fun _ hm => by simp at hm, α, le_antisymm hle1 h1, by simp [gaussSigProd]⟩
    · rw [ite_eq_right hle1]; have hα2 : 2 ≤ gaussNormSq α := Int.add_one_le_of_lt (not_le.mp hle1)
      have hα_ne : α ≠ 0 := (gaussNormSq_pos_iff α).mp (by linarith)
      obtain ⟨π₀, hlpf₀⟩ := exists_isGaussLPF hα2
      have hne_list : gaussPrimaryDivisorList α ≠ [] := fun hemp => by
        have hm := (mem_gaussPrimaryDivisorList_iff hα_ne).mpr ⟨hlpf₀.1, hlpf₀.2.1⟩
        rw [hemp] at hm; simp at hm
      cases hlst : gaussPrimaryDivisorList α with
      | nil => exact absurd hlst hne_list
      | cons d ds =>
        dsimp only; set π := gaussMinLexList d ds
        obtain ⟨hπ_mem, hπ_min⟩ := gaussMinLexList_spec ds d
        have hπ_in : π ∈ gaussPrimaryDivisorList α := hlst ▸ hπ_mem
        obtain ⟨hπ_pr, hπ_dvd⟩ := (mem_gaussPrimaryDivisorList_iff hα_ne).mp hπ_in
        have hlpf : IsGaussLPF π α := ⟨hπ_pr, hπ_dvd, fun q hq hqd => hπ_min q (hlst ▸ (mem_gaussPrimaryDivisorList_iff hα_ne).mpr ⟨hq, hqd⟩)⟩
        have hπ_ne : π ≠ 0 := (gaussNormSq_pos_iff π).mp (by linarith [hπ_pr.2.1])
        set cof := gaussDivExact α π; have hα_eq : α = π * cof := gaussDivExact_spec hπ_ne hπ_dvd
        have hcof_ne : cof ≠ 0 := fun h0 => hα_ne (by rw [hα_eq, h0, mul_zero])
        have hdec := gaussPrimaryDecompose hcof_ne; set β := gaussPrimaryPart cof
        have hβ_ns : gaussNormSq β = gaussNormSq cof := by have h := congrArg gaussNormSq hdec.2.2; rw [gaussNormSq_mul, hdec.1, one_mul] at h; exact h
        have hβ_pos : 1 ≤ gaussNormSq β := (gaussNormSq_pos_iff β).mpr fun h0 => by have := hdec.2.1.1; rw [h0] at this; simp at this
        have hlt_ns : gaussNormSq β < gaussNormSq α := by rw [hβ_ns, hα_eq, gaussNormSq_mul]; nlinarith [hπ_pr.2.1]
        have hlt_nat : (gaussNormSq β).toNat < (gaussNormSq α).toNat := by
          rw [← Int.ofNat_lt, Int.toNat_of_nonneg (by linarith), Int.toNat_of_nonneg (by linarith)]; exact hlt_ns
        have hfac_β := gaussFactorListFuel_spec fuel β hβ_pos (Nat.le_of_lt_succ (lt_of_lt_of_le hlt_nat hle))
        obtain ⟨hpw', hspec', u', hu', hβ_eq⟩ := hfac_β
        set u := gaussPrimaryUnit cof * u'; have hu_ns : gaussNormSq u = 1 := by unfold u; rw [gaussNormSq_mul, hdec.1, hu', one_mul]
        have hα_prod : α = u * (π * gaussSigProd (gaussFactorListFuel fuel β)) := by rw [hα_eq]; (conv_lhs => rw [← hdec.2.2, hβ_eq]); dsimp only [u]; ring
        cases hrec : gaussFactorListFuel fuel β with
        | nil =>
          rw [hrec] at hα_prod
          exact ⟨List.pairwise_cons.mpr ⟨fun _ hm => by simp at hm, List.Pairwise.nil⟩, fun pe hpe => by rw [List.mem_singleton.mp hpe]; exact ⟨hπ_pr, le_rfl⟩, u, hu_ns, by simpa [gaussSigProd] using hα_prod⟩
        | cons hd tl =>
          rcases hd with ⟨π', e'⟩
          have hfac_β' : IsGaussPrimaryFactorization β ((π', e') :: tl) := hrec ▸ ⟨hpw', hspec', u', hu', hβ_eq⟩
          have hpw'' := hfac_β'.1; have hspec'' := hfac_β'.2.1
          have hπ'_lpf := isGaussLPF_of_factorization_head hfac_β'
          have hβ_d_α : β ∣ α := ⟨gaussPrimaryUnit cof * π, by rw [hα_eq]; (conv_lhs => rw [← hdec.2.2]); ring⟩
          have hle_π : gaussLexLE π π' := hlpf.2.2 π' hπ'_lpf.1 (dvd_trans hπ'_lpf.2.1 hβ_d_α)
          rw [hrec] at hα_prod; dsimp only
          by_cases heq_π : π = π'
          · rw [ite_eq_left heq_π]; subst heq_π
            refine ⟨List.pairwise_cons.mpr (List.pairwise_cons.mp hpw''), fun pe hpe => (List.mem_cons.mp hpe).elim (by rintro rfl; exact ⟨hπ_pr, by linarith⟩) (fun htl => hspec'' pe (List.mem_cons_of_mem _ htl)), u, hu_ns, ?_⟩
            unfold gaussSigProd at hα_prod ⊢; simp only [List.map_cons, List.prod_cons, pow_succ'] at hα_prod ⊢; linear_combination hα_prod
          · rw [ite_eq_right heq_π]
            have hlt_π : gaussLexLT π π' := hle_π.elim id (fun h => absurd h heq_π)
            exact ⟨List.pairwise_cons.mpr ⟨fun pe hpe => (List.mem_cons.mp hpe).elim (· ▸ hlt_π) (fun htl => gaussLexLT_trans hlt_π ((List.pairwise_cons.mp hpw'').1 pe htl)), hpw''⟩,
              fun pe hpe => (List.mem_cons.mp hpe).elim (· ▸ ⟨hπ_pr, le_rfl⟩) (hspec'' pe), u, hu_ns, by simpa [gaussSigProd] using hα_prod⟩

def gaussFactorList (α : GaussInt) : List (GaussInt × ℕ) :=
  if α = 0 then [] else gaussFactorListFuel (gaussNormSq α).toNat α
def gaussBigOmega (α : GaussInt) : ℕ := gaussBigOmegaOf (gaussFactorList α)
def gaussQuarterTurnRotor (α : GaussInt) : GaussInt := gaussI ^ gaussBigOmega α
private lemma gaussFactorList_spec {α : GaussInt} (hα : α ≠ 0) : IsGaussPrimaryFactorization α (gaussFactorList α) := by
  unfold gaussFactorList; rw [ite_eq_right hα]; exact gaussFactorListFuel_spec _ α ((gaussNormSq_pos_iff α).mpr hα) le_rfl
theorem gaussFactorList_eq_of_fac {α : GaussInt} {fs : List (GaussInt × ℕ)} (hfac : IsGaussPrimaryFactorization α fs) : gaussFactorList α = fs := by
  have ⟨hpw, hs, u, hu, hα_eq⟩ := hfac
  have hnz : gaussSigProd fs ≠ 0 := by
    clear hpw hα_eq u hu hfac; induction fs with
    | nil => intro h; have := congrArg GaussInt.re h; simp [gaussSigProd] at this
    | cons pe rest ih => unfold gaussSigProd; rw [List.map_cons, List.prod_cons]; exact mul_ne_zero (pow_ne_zero _ ((gaussNormSq_pos_iff _).mp (by linarith [(hs pe List.mem_cons_self).1.2.1]))) (ih fun q hq => hs q (List.mem_cons_of_mem pe hq))
  exact isGaussPrimaryFactorization_unique _ fs α (gaussFactorList_spec (hα_eq ▸ mul_ne_zero ((gaussNormSq_pos_iff u).mp (by linarith)) hnz)) hfac
private def expandGaussFactors : List (GaussInt × ℕ) → List GaussInt
  | [] => [] | (π, e) :: rest => List.replicate e π ++ expandGaussFactors rest
private lemma expandGaussFactors_props (fs : List (GaussInt × ℕ)) (hs : ∀ pe ∈ fs, isGaussPrimaryPrime pe.1 ∧ 1 ≤ pe.2) :
    (expandGaussFactors fs).length = gaussBigOmegaOf fs ∧ (expandGaussFactors fs).prod = gaussSigProd fs ∧ ∀ π ∈ expandGaussFactors fs, isGaussPrimaryPrime π := by
  have hrep : ∀ (e : ℕ) (π : GaussInt), (List.replicate e π).length = e ∧ (List.replicate e π).prod = π ^ e ∧ ∀ q ∈ List.replicate e π, q = π := fun e π => by
    induction e with | zero => simp | succ k ih => simp [List.replicate_succ, ih.1, ih.2.1, pow_succ', List.mem_replicate]
  induction fs with | nil => simp [expandGaussFactors, gaussBigOmegaOf, gaussSigProd] | cons pe rest ih =>
    obtain ⟨hl, hp, hpr⟩ := ih (fun q hq => hs q (List.mem_cons_of_mem pe hq)); obtain ⟨r1, r2, r3⟩ := hrep pe.2 pe.1
    simp only [expandGaussFactors, gaussBigOmegaOf, gaussSigProd] at hl hp ⊢; simp only [List.length_append, List.prod_append, List.mem_append, List.map_cons, List.sum_cons, List.prod_cons]
    exact ⟨by rw [r1, hl], by rw [r2, hp], fun q hq => hq.elim (fun h => (r3 q h) ▸ (hs pe List.mem_cons_self).1) (hpr q)⟩
/-- Exact 1-bit `Q₁` multiplication carry iff (`u_cof ∈ {1, i}`). -/
theorem gaussPrimaryUnit_mul_Q1_iff {α β : GaussInt} (hα : gaussInPrimaryQ1 α) (hβ : gaussInPrimaryQ1 β) :
    (gaussPrimaryUnit (α * β) = gaussI ↔ α.re * β.re ≤ α.im * β.im) ∧ (gaussPrimaryUnit (α * β) = 1 ↔ α.im * β.im < α.re * β.re) := by
  have hi_ne1 : gaussI ≠ 1 := fun h => by have := congrArg GaussInt.re h; simp [gaussI] at this
  have hre : (α * β).re = α.re * β.re - α.im * β.im := gauss_mul_re α β; have him : (α * β).im = α.re * β.im + α.im * β.re := gauss_mul_im α β
  have him_nn : 0 ≤ (α * β).im := by rw [him]; nlinarith [hα.1, hα.2, hβ.1, hβ.2]
  by_cases hle : α.re * β.re ≤ α.im * β.im
  · have him_pos : 0 < (α * β).im := (eq_or_lt_of_le hα.2).elim (fun ha0 => (eq_or_lt_of_le hβ.2).elim (fun hb0 => False.elim (by nlinarith [hα.1, hβ.1])) fun _ => by rw [him, ← ha0]; nlinarith [hα.1]) (fun ha_pos => by rw [him]; nlinarith [hα.1, hβ.1, ha_pos, hβ.2])
    have hu : gaussPrimaryUnit (α * β) = gaussI := by unfold gaussPrimaryUnit; rw [ite_eq_right (fun h => by linarith [h.1]), ite_eq_left ⟨by linarith, him_pos⟩]
    rw [hu]; exact ⟨⟨fun _ => hle, fun _ => rfl⟩, ⟨fun h => absurd h hi_ne1, fun h => by exfalso; linarith⟩⟩
  · have hlt : α.im * β.im < α.re * β.re := lt_of_not_ge hle; have hu : gaussPrimaryUnit (α * β) = 1 := by unfold gaussPrimaryUnit; rw [ite_eq_left ⟨by linarith, him_nn⟩]
    rw [hu]; exact ⟨⟨fun h => absurd h.symm hi_ne1, fun h => by exfalso; linarith⟩, ⟨fun _ => hlt, fun _ => rfl⟩⟩
theorem gaussBigOmega_unit {u : GaussInt} (hu : gaussNormSq u = 1) : gaussBigOmega u = 0 := by
  unfold gaussBigOmega; rw [gaussFactorList_eq_of_fac (fs := []) ⟨List.Pairwise.nil, fun _ h => by simp at h, u, hu, by simp [gaussSigProd]⟩]; rfl
theorem gaussBigOmega_prime {π : GaussInt} (hπ : isGaussPrimaryPrime π) : gaussBigOmega π = 1 := by
  unfold gaussBigOmega; rw [gaussFactorList_eq_of_fac (fs := [(π, 1)]) ⟨List.pairwise_cons.mpr ⟨fun _ h => by simp at h, List.Pairwise.nil⟩,
    fun pe h => by rw [List.mem_singleton.mp h]; exact ⟨hπ, le_rfl⟩, 1, by simp [gaussNormSq], by simp [gaussSigProd]⟩]; simp [gaussBigOmegaOf]
theorem gaussBigOmega_unit_mul {u α : GaussInt} (hu : gaussNormSq u = 1) (hα : α ≠ 0) : gaussBigOmega (u * α) = gaussBigOmega α := by
  obtain ⟨hpw, hsp, v, hv, hα_eq⟩ := gaussFactorList_spec hα
  unfold gaussBigOmega; rw [gaussFactorList_eq_of_fac (fs := gaussFactorList α) ⟨hpw, hsp, u * v, by rw [gaussNormSq_mul, hu, hv, mul_one], by (conv_lhs => rw [hα_eq]); ring⟩]
theorem gaussBigOmega_primaryPart {z : GaussInt} (hz : z ≠ 0) : gaussBigOmega (gaussPrimaryPart z) = gaussBigOmega z := by
  have hdec := gaussPrimaryDecompose hz
  exact (gaussBigOmega_unit_mul hdec.1 (fun h0 => hz (by rw [← hdec.2.2, h0, mul_zero]))).symm.trans (by rw [hdec.2.2])
theorem gaussBigOmega_mul {α β : GaussInt} (hα : α ≠ 0) (hβ : β ≠ 0) : gaussBigOmega (α * β) = gaussBigOmega α + gaussBigOmega β := by
  obtain ⟨_, hs1, u₁, hu₁, hα_eq⟩ := gaussFactorList_spec hα; obtain ⟨_, hs2, u₂, hu₂, hβ_eq⟩ := gaussFactorList_spec hβ; obtain ⟨_, hs3, u₃, hu₃, hαβ_eq⟩ := gaussFactorList_spec (mul_ne_zero hα hβ)
  obtain ⟨hl1, hp1, hpr1⟩ := expandGaussFactors_props _ hs1; obtain ⟨hl2, hp2, hpr2⟩ := expandGaussFactors_props _ hs2; obtain ⟨hl3, hp3, hpr3⟩ := expandGaussFactors_props _ hs3
  have hconj : ∀ u : GaussInt, gaussNormSq u = 1 → u * gaussConj u = 1 := fun u hu => by rcases (gaussNormSq_eq_one_iff u).mp hu with rfl | rfl | rfl | rfl <;> ext <;> simp [gaussConj, gaussI]
  have heq : u₃ * (expandGaussFactors (gaussFactorList (α * β))).prod = (u₁ * u₂) * (expandGaussFactors (gaussFactorList α) ++ expandGaussFactors (gaussFactorList β)).prod := by
    (conv_lhs => rw [hp3, ← hαβ_eq, hα_eq, hβ_eq]); (conv_rhs => rw [List.prod_append, hp1, hp2]); ring
  have hlen := ring_primeList_length_unique gaussNormSq gaussNormSq_mul (by simp [gaussNormSq]) (by simp [gaussNormSq]) gaussNormSq_pos_iff isGaussPrimaryPrime (fun _ h => h.2.1)
    (fun _ _ _ h => isGaussPrimaryPrime_dvd_mul h) (fun _ _ hp hq hd => hq.2.2 _ hp.1 hp.2.1 hd) gaussConj hconj _ _ u₃ (u₁ * u₂) hu₃ (by rw [gaussNormSq_mul, hu₁, hu₂, mul_one]) hpr3 (fun q hq => (List.mem_append.mp hq).elim (hpr1 q) (hpr2 q)) heq
  unfold gaussBigOmega; rw [← hl3, hlen, List.length_append, hl1, hl2]
theorem gaussBigOmega_Q1_mul_additive {α β : GaussInt} (hα : gaussInPrimaryQ1 α) (hβ : gaussInPrimaryQ1 β) :
    gaussBigOmega (gaussPrimaryPart (α * β)) = gaussBigOmega α + gaussBigOmega β ∧ gaussQuarterTurnRotor (gaussPrimaryPart (α * β)) = gaussQuarterTurnRotor α * gaussQuarterTurnRotor β := by
  have hα_ne : α ≠ 0 := fun h0 => by have := hα.1; rw [h0] at this; simp at this
  have hβ_ne : β ≠ 0 := fun h0 => by have := hβ.1; rw [h0] at this; simp at this
  have hbo : gaussBigOmega (gaussPrimaryPart (α * β)) = gaussBigOmega α + gaussBigOmega β := by rw [gaussBigOmega_primaryPart (mul_ne_zero hα_ne hβ_ne), gaussBigOmega_mul hα_ne hβ_ne]
  exact ⟨hbo, by unfold gaussQuarterTurnRotor; rw [hbo, pow_add]⟩
-- SECTION 2: EISENSTEIN NATIVE Ω_E, S₆ PRIMARY DECOMPOSE & 1-BIT S₆ CARRY
instance : NoZeroDivisors EisenInt where
  eq_zero_or_eq_zero_of_mul_eq_zero {a b} hab := (mul_eq_zero.mp (by rw [← eisenNormSq_mul, hab, (eisenNormSq_eq_zero_iff 0).mpr rfl])).imp (eisenNormSq_eq_zero_iff a).mp (eisenNormSq_eq_zero_iff b).mp
def eisenZeta6 : EisenInt := ⟨1, 1⟩
def eisenInPrimaryS6 (z : EisenInt) : Prop := eisenInPrimaryWedge z
def eisenPrimaryUnit (z : EisenInt) : EisenInt :=
  if 0 ≤ z.om ∧ z.om < z.re then 1 else if 0 < z.re ∧ z.re ≤ z.om then eisenZeta6 else if z.re ≤ 0 ∧ 0 < z.om then ⟨0, 1⟩
  else if z.re < z.om ∧ z.om ≤ 0 then -1 else if z.re < 0 ∧ z.om ≤ z.re then ⟨-1, -1⟩ else ⟨0, -1⟩
def eisenPrimaryPart (z : EisenInt) : EisenInt := eisenConj (eisenPrimaryUnit z) * z
private lemma eisen_mul_conj_eq' (π : EisenInt) : π * eisenConj π = ⟨eisenNormSq π, 0⟩ := EisenInt.ext (by simp [eisenConj, eisenNormSq]; ring) (by simp [eisenConj]; ring)
theorem eisenNormSq_eq_one_iff (u : EisenInt) :
    eisenNormSq u = 1 ↔ u = 1 ∨ u = eisenZeta6 ∨ u = ⟨0, 1⟩ ∨ u = -1 ∨ u = ⟨-1, -1⟩ ∨ u = ⟨0, -1⟩ := by
  have hnn : ∀ x : ℤ, 0 ≤ x * x := fun x => (Int.le_total x 0).elim (fun hx => Int.neg_mul_neg x x ▸ Int.mul_nonneg (Int.neg_nonneg_of_nonpos hx) (Int.neg_nonneg_of_nonpos hx)) (fun hx => Int.mul_nonneg hx hx)
  have hz2 : (0 : ℤ) ≤ 2 := Int.natCast_nonneg 2; have h4sq : ∀ x : ℤ, 2 ≤ x → 4 ≤ x * x := fun x hx => Int.mul_le_mul hx hx hz2 (Int.le_trans hz2 hx)
  constructor
  · intro h; have h4 : (2 * u.re - u.om) * (2 * u.re - u.om) + 3 * (u.om * u.om) = 4 := by rw [show (2 * u.re - u.om) * (2 * u.re - u.om) + 3 * (u.om * u.om) = 4 * eisenNormSq u by unfold eisenNormSq; ring, h]; rfl
    have h3le : 3 * (u.om * u.om) ≤ 4 := by have ha := Int.add_le_add_right (hnn (2 * u.re - u.om)) (3 * (u.om * u.om)); rwa [Int.zero_add, h4] at ha
    have hom_tri : u.om = -1 ∨ u.om = 0 ∨ u.om = 1 := (Int.le_total u.om (-2)).elim (fun hm2 => False.elim (by have hc := Int.mul_le_mul_of_nonneg_left (Int.neg_mul_neg u.om u.om ▸ h4sq (-u.om) (by have hn := Int.neg_le_neg hm2; rwa [show -(-2 : ℤ) = 2 by rfl] at hn)) (Int.natCast_nonneg 3); have hle := Int.le_trans hc h3le; cases hle)) fun hge2 => (Int.lt_or_eq_of_le hge2).elim (fun hgt2 => (Int.lt_or_eq_of_le (show (-1 : ℤ) ≤ u.om from by have ha := Int.add_one_le_of_lt hgt2; rwa [show (-2 : ℤ) + 1 = -1 by rfl] at ha)).elim (fun hgt1 => (Int.lt_or_eq_of_le (show (0 : ℤ) ≤ u.om from by have ha := Int.add_one_le_of_lt hgt1; rwa [show (-1 : ℤ) + 1 = 0 by rfl] at ha)).elim (fun hgt0 => (Int.lt_or_eq_of_le (show (1 : ℤ) ≤ u.om from by have ha := Int.add_one_le_of_lt hgt0; rwa [show (0 : ℤ) + 1 = 1 by rfl] at ha)).elim (fun hgt1p => False.elim (by have hc := Int.mul_le_mul_of_nonneg_left (h4sq u.om (by have ha := Int.add_one_le_of_lt hgt1p; rwa [show (1 : ℤ) + 1 = 2 by rfl] at ha)) (Int.natCast_nonneg 3); have hle := Int.le_trans hc h3le; cases hle)) fun heq1p => Or.inr (Or.inr heq1p.symm)) fun heq0 => Or.inr (Or.inl heq0.symm)) fun heq1 => Or.inl heq1.symm) fun heq2 => False.elim (by rw [← heq2] at h3le; cases h3le)
    have h4nz : (4 : ℤ) ≠ 0 := fun h0 => by cases h0
    rcases hom_tri with hom | hom | hom <;> rw [hom] at h4
    · have hm : u.re * (u.re + 1) = 0 := (Int.mul_eq_zero.mp (by rw [show (4 : ℤ) * (u.re * (u.re + 1)) = (2 * u.re - -1) * (2 * u.re - -1) + 3 * (-1 * -1) - 4 by ring, h4]; rfl)).resolve_left h4nz; exact (Int.mul_eq_zero.mp hm).elim (fun hr => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (EisenInt.ext hr hom)))))) fun hr => Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (EisenInt.ext (by rw [show u.re = u.re + 1 - 1 by ring, hr]; rfl) hom)))))
    · have hm : (u.re - 1) * (u.re + 1) = 0 := (Int.mul_eq_zero.mp (by rw [show (4 : ℤ) * ((u.re - 1) * (u.re + 1)) = (2 * u.re - 0) * (2 * u.re - 0) + 3 * (0 * 0) - 4 by ring, h4]; rfl)).resolve_left h4nz; exact (Int.mul_eq_zero.mp hm).elim (fun hr => Or.inl (EisenInt.ext (Int.sub_eq_zero.mp hr) hom)) fun hr => Or.inr (Or.inr (Or.inr (Or.inl (EisenInt.ext (by rw [show u.re = u.re + 1 - 1 by ring, hr]; rfl) hom))))
    · have hm : (u.re - 1) * u.re = 0 := (Int.mul_eq_zero.mp (by rw [show (4 : ℤ) * ((u.re - 1) * u.re) = (2 * u.re - 1) * (2 * u.re - 1) + 3 * (1 * 1) - 4 by ring, h4]; rfl)).resolve_left h4nz; exact (Int.mul_eq_zero.mp hm).elim (fun hr => Or.inr (Or.inl (EisenInt.ext (Int.sub_eq_zero.mp hr) hom))) fun hr => Or.inr (Or.inr (Or.inl (EisenInt.ext hr hom)))
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> rfl
theorem eisenPrimaryDecompose {z : EisenInt} (hz : z ≠ 0) :
    eisenNormSq (eisenPrimaryUnit z) = 1 ∧ eisenInPrimaryS6 (eisenPrimaryPart z) ∧ eisenPrimaryUnit z * eisenPrimaryPart z = z := by
  have hunit : ∀ u : EisenInt, u = 1 ∨ u = eisenZeta6 ∨ u = ⟨0, 1⟩ ∨ u = -1 ∨ u = ⟨-1, -1⟩ ∨ u = ⟨0, -1⟩ → eisenNormSq u = 1 ∧ u * eisenConj u = 1 :=
    fun u hu => by rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp [eisenNormSq, eisenZeta6], by ext <;> simp [eisenConj, eisenZeta6]⟩
  unfold eisenPrimaryPart eisenPrimaryUnit eisenInPrimaryS6 eisenInPrimaryWedge; split_ifs with h1 h2 h3 h4 h5
  · obtain ⟨hn, hm⟩ := hunit 1 (Or.inl rfl); exact ⟨hn, by simpa [eisenConj] using ⟨h1.2, h1.1⟩, by rw [← mul_assoc, hm, one_mul]⟩
  · obtain ⟨hn, hm⟩ := hunit eisenZeta6 (Or.inr (Or.inl rfl)); refine ⟨hn, ?_, by rw [← mul_assoc, hm, one_mul]⟩; simp [eisenConj, eisenZeta6]; exact ⟨by linarith [h2.1], by linarith [h2.2]⟩
  · obtain ⟨hn, hm⟩ := hunit ⟨0, 1⟩ (Or.inr (Or.inr (Or.inl rfl))); refine ⟨hn, ?_, by rw [← mul_assoc, hm, one_mul]⟩; simp [eisenConj]; exact ⟨by linarith [h3.2], by linarith [h3.1]⟩
  · obtain ⟨hn, hm⟩ := hunit (-1) (Or.inr (Or.inr (Or.inr (Or.inl rfl)))); refine ⟨hn, ?_, by rw [← mul_assoc, hm, one_mul]⟩; simp [eisenConj]; exact ⟨by linarith [h4.1], by linarith [h4.2]⟩
  · obtain ⟨hn, hm⟩ := hunit ⟨-1, -1⟩ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))); refine ⟨hn, ?_, by rw [← mul_assoc, hm, one_mul]⟩; simp [eisenConj]; exact ⟨by linarith [h5.1], by linarith [h5.2]⟩
  · obtain ⟨hn, hm⟩ := hunit ⟨0, -1⟩ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
    have hom_neg : z.om < 0 := by
      by_contra hge; have hom0 := not_lt.mp hge
      by_cases hre0 : z.re ≤ 0
      · exact (eq_or_lt_of_le hom0).elim (fun heq => h4 ⟨lt_of_le_of_ne (by linarith) fun h => hz (EisenInt.ext (by rw [h, ← heq]; rfl) heq.symm), heq.symm.le⟩) fun hpos => h3 ⟨hre0, hpos⟩
      · exact (lt_or_ge z.om z.re).elim (fun hlt => h1 ⟨hom0, hlt⟩) fun hge' => h2 ⟨lt_of_not_ge hre0, hge'⟩
    have hre_nn : 0 ≤ z.re := by by_contra hlt; exact (le_or_gt z.om z.re).elim (fun hle => h5 ⟨not_le.mp hlt, hle⟩) fun hgt => h4 ⟨hgt, hom_neg.le⟩
    refine ⟨hn, ?_, by rw [← mul_assoc, hm, one_mul]⟩; simp [eisenConj]; exact ⟨by linarith, hre_nn⟩
/-- Exact 1-bit `S₆` multiplication carry iff (`u_cof ∈ {1, eisenZeta6}`). -/
theorem eisenPrimaryUnit_mul_S6_iff {α β : EisenInt} (hα : eisenInPrimaryS6 α) (hβ : eisenInPrimaryS6 β) :
    (eisenPrimaryUnit (α * β) = eisenZeta6 ↔ α.re * β.re ≤ α.re * β.om + α.om * β.re) ∧ (eisenPrimaryUnit (α * β) = 1 ↔ α.re * β.om + α.om * β.re < α.re * β.re) := by
  have hz6_ne1 : eisenZeta6 ≠ 1 := fun h => by have := congrArg EisenInt.om h; simp [eisenZeta6] at this
  have hre_pos : 0 < (α * β).re := by rw [eisen_mul_re]; nlinarith [hα.1, hα.2, hβ.1, hβ.2]
  have hom_nn : 0 ≤ (α * β).om := by rw [eisen_mul_om]; nlinarith [hα.1, hα.2, hβ.1, hβ.2]
  by_cases hle : α.re * β.re ≤ α.re * β.om + α.om * β.re
  · have hu : eisenPrimaryUnit (α * β) = eisenZeta6 := by unfold eisenPrimaryUnit; rw [ite_eq_right (fun h => by rw [eisen_mul_re, eisen_mul_om] at h; linarith [h.2]), ite_eq_left ⟨hre_pos, by rw [eisen_mul_re, eisen_mul_om]; linarith⟩]
    rw [hu]; exact ⟨⟨fun _ => hle, fun _ => rfl⟩, ⟨fun h => absurd h hz6_ne1, fun h => by exfalso; linarith⟩⟩
  · have hlt : α.re * β.om + α.om * β.re < α.re * β.re := lt_of_not_ge hle; have hu : eisenPrimaryUnit (α * β) = 1 := by unfold eisenPrimaryUnit; rw [ite_eq_left ⟨hom_nn, by rw [eisen_mul_re, eisen_mul_om]; linarith⟩]
    rw [hu]; exact ⟨⟨fun h => absurd h.symm hz6_ne1, fun h => by exfalso; linarith⟩, ⟨fun _ => hlt, fun _ => rfl⟩⟩
def isEisenPrimaryPrime (π : EisenInt) : Prop := eisenInPrimaryS6 π ∧ 2 ≤ eisenNormSq π ∧ ∀ δ : EisenInt, eisenInPrimaryS6 δ → 2 ≤ eisenNormSq δ → δ ∣ π → δ = π
theorem eisenPrime_iff_squareCutoff {α : EisenInt} (hS : eisenInPrimaryS6 α) (h2 : 2 ≤ eisenNormSq α) :
    isEisenPrimaryPrime α ↔ ∀ δ : EisenInt, eisenInPrimaryS6 δ → 2 ≤ eisenNormSq δ → eisenNormSq δ * eisenNormSq δ ≤ eisenNormSq α → ¬ (δ ∣ α) := by
  constructor
  · intro hpr δ hδS hδ2 hsq hdvd; have heq := hpr.2.2 δ hδS hδ2 hdvd; subst heq; nlinarith
  · intro hcut; refine ⟨hS, h2, fun δ hδS hδ2 ⟨γ, hγ⟩ => ?_⟩; have hmul : eisenNormSq α = eisenNormSq δ * eisenNormSq γ := by rw [hγ, eisenNormSq_mul]
    have hγ_ne : γ ≠ 0 := fun h0 => by rw [h0, (eisenNormSq_eq_zero_iff 0).mpr rfl, mul_zero] at hmul; linarith
    have hdec := eisenPrimaryDecompose hγ_ne; set γ₁ := eisenPrimaryPart γ
    have hγ₁_ns : eisenNormSq γ₁ = eisenNormSq γ := by have := congrArg eisenNormSq hdec.2.2; rw [eisenNormSq_mul, hdec.1, one_mul] at this; exact this
    by_cases hγ1 : eisenNormSq γ₁ = 1
    · have h4 : (2 * γ₁.re - γ₁.om) ^ 2 + 3 * γ₁.om ^ 2 = 4 := by unfold eisenNormSq at hγ1; linarith
      have hom0 : γ₁.om = 0 := by by_contra hnz; have hom1 : 1 ≤ γ₁.om := Int.add_one_le_of_lt (lt_of_le_of_ne hdec.2.1.2 (Ne.symm hnz)); have hsub : 3 ≤ 2 * γ₁.re - γ₁.om := (by linarith [Int.add_one_le_of_lt hdec.2.1.1, hom1]); nlinarith [sq_nonneg (2 * γ₁.re - γ₁.om - 3), hom1]
      rw [hom0] at h4; have hq1 : γ₁ = 1 := EisenInt.ext (sub_eq_zero.mp ((mul_eq_zero.mp (by linarith : (γ₁.re - 1) * (γ₁.re + 1) = 0)).resolve_right fun h => by linarith [hdec.2.1.1, hom0])) hom0
      have hu_eq : α = eisenPrimaryUnit γ * δ := by (conv_lhs => rw [hγ, ← hdec.2.2, hq1, mul_one]); ring
      have hu1 : eisenPrimaryUnit γ = 1 := by rcases (eisenNormSq_eq_one_iff _).mp hdec.1 with h | h | h | h | h | h; exact h; all_goals (exfalso; have ha1 := hS.1; have ha2 := hS.2; rw [hu_eq, h] at ha1 ha2; simp [eisenZeta6] at ha1 ha2; linarith [hδS.1, hδS.2])
      rw [hu1, one_mul] at hu_eq; exact hu_eq.symm
    · have hγ₂ : 2 ≤ eisenNormSq γ₁ := by have := (eisenNormSq_pos_iff γ₁).mpr fun h0 => hγ_ne ((eisenNormSq_eq_zero_iff γ).mp (hγ₁_ns ▸ (eisenNormSq_eq_zero_iff γ₁).mpr h0)); by_contra hlt; exact hγ1 (by linarith)
      rcases le_or_gt (eisenNormSq δ) (eisenNormSq γ₁) with _ | _
      · exact False.elim (hcut δ hδS hδ2 (by nlinarith [hγ₁_ns]) ⟨γ, hγ⟩)
      · exact False.elim (hcut γ₁ hdec.2.1 hγ₂ (by nlinarith [hγ₁_ns]) ⟨eisenPrimaryUnit γ * δ, by (conv_lhs => rw [hγ, ← hdec.2.2]); ring⟩)
def eisenPrimaryPrimeCutoffBox (α : EisenInt) : Finset EisenInt :=
  let r : ℤ := (2 * isqrtExec (isqrtExec (eisenNormSq α).toNat) + 1 : ℤ)
  (Finset.Icc (1 : ℤ) r ×ˢ Finset.Icc (0 : ℤ) r).image (fun p => (⟨p.1, p.2⟩ : EisenInt))
theorem isEisenPrimaryPrime_iff_box (α : EisenInt) :
    isEisenPrimaryPrime α ↔
      eisenInPrimaryS6 α ∧ 2 ≤ eisenNormSq α ∧
      ∀ δ ∈ eisenPrimaryPrimeCutoffBox α,
        eisenInPrimaryS6 δ → 2 ≤ eisenNormSq δ → eisenNormSq δ * eisenNormSq δ ≤ eisenNormSq α → ¬ (δ ∣ α) := by
  constructor
  · intro hpr; exact ⟨hpr.1, hpr.2.1, fun δ _ hδS hδ2 hsq => (eisenPrime_iff_squareCutoff hpr.1 hpr.2.1).mp hpr δ hδS hδ2 hsq⟩
  · rintro ⟨hαS, hα2, hbox⟩; rw [eisenPrime_iff_squareCutoff hαS hα2]; intro δ hδS hδ2 hsq hdvd
    have hmem : δ ∈ eisenPrimaryPrimeCutoffBox α := by
      set n : ℕ := (eisenNormSq α).toNat; set m : ℕ := isqrtExec n; set s : ℕ := isqrtExec m
      have hn_eq : (n : ℤ) = eisenNormSq α := Int.toNat_of_nonneg (by linarith)
      have hm_lt : (n : ℤ) < ((m : ℤ) + 1) * ((m : ℤ) + 1) := by exact_mod_cast (isqrtExec_spec n).2
      have hs_lt : (m : ℤ) < ((s : ℤ) + 1) * ((s : ℤ) + 1) := by exact_mod_cast (isqrtExec_spec m).2
      have hδ_le_m : eisenNormSq δ ≤ (m : ℤ) := by by_contra hgt; have hm1 : (m : ℤ) + 1 ≤ eisenNormSq δ := Int.add_one_le_of_lt (lt_of_not_ge hgt); nlinarith
      have h4_bd : (2 * δ.re - δ.om) ^ 2 + 3 * δ.om ^ 2 ≤ 4 * (m : ℤ) := by unfold eisenNormSq at hδ_le_m; linarith
      have hre_bd : δ.re ≤ 2 * (s : ℤ) + 1 := by
        by_contra hgt; have hr1 : 2 * (s : ℤ) + 2 ≤ δ.re := Int.add_one_le_of_lt (lt_of_not_ge hgt)
        have h2re : δ.re ≤ 2 * δ.re - δ.om := by linarith [hδS.1]
        nlinarith [sq_nonneg δ.om]
      have hom_bd : δ.om ≤ 2 * (s : ℤ) + 1 := by linarith [hδS.1]
      exact Finset.mem_image.mpr ⟨(δ.re, δ.om), Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by linarith [hδS.1, hδS.2], hre_bd⟩, Finset.mem_Icc.mpr ⟨hδS.2, hom_bd⟩⟩, by ext <;> rfl⟩
    exact hbox δ hmem hδS hδ2 hsq hdvd
instance instDecidableEisenInPrimaryS6 : DecidablePred eisenInPrimaryS6 := fun z =>
  decidable_of_iff (z.om < z.re ∧ 0 ≤ z.om) Iff.rfl
instance instDecidableIsEisenPrimaryPrime : DecidablePred isEisenPrimaryPrime := fun α =>
  decidable_of_iff _ (isEisenPrimaryPrime_iff_box α).symm
private lemma exists_eisen_squareCutoff_divisor_of_not_prime {α : EisenInt}
    (hS : eisenInPrimaryS6 α) (h2 : 2 ≤ eisenNormSq α) (hnp : ¬ isEisenPrimaryPrime α) :
    ∃ δ : EisenInt, eisenInPrimaryS6 δ ∧ 2 ≤ eisenNormSq δ ∧ eisenNormSq δ * eisenNormSq δ ≤ eisenNormSq α ∧ δ ∣ α := by
  let S := (eisenPrimaryPrimeCutoffBox α).filter (fun δ =>
    eisenInPrimaryS6 δ ∧ 2 ≤ eisenNormSq δ ∧ eisenNormSq δ * eisenNormSq δ ≤ eisenNormSq α ∧ δ ∣ α)
  have hne : S.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; intro hemp; apply hnp
    rw [isEisenPrimaryPrime_iff_box]; refine ⟨hS, h2, fun δ hδm hδS hδ2 hsq hdvd => ?_⟩
    have hmem : δ ∈ S := Finset.mem_filter.mpr ⟨hδm, hδS, hδ2, hsq, hdvd⟩
    rw [hemp] at hmem; simp at hmem
  obtain ⟨δ, hδ⟩ := hne; exact ⟨δ, (Finset.mem_filter.mp hδ).2⟩
private lemma eisen_bezout_aux : ∀ (n : ℕ) (x y : EisenInt), (eisenNormSq y).toNat = n → ∃ g u v : EisenInt, g ∣ x ∧ g ∣ y ∧ g = u * x + v * y := by
  intro n; induction n using Nat.strong_induction_on with | ind n ih =>
    intro x y hn; by_cases hy : y = 0; · subst hy; exact ⟨x, 1, 0, dvd_refl x, dvd_zero x, by ring⟩
    set sig := eisenQRSignature x y; have hrec := eisenQRSignature_reconstruct hy (α := x); have hbd := eisenQRSignature_normSq_bound x y
    have hlt : (eisenNormSq sig.remainder).toNat < n := by rw [← hn, ← Int.ofNat_lt, Int.toNat_of_nonneg (eisenNormSq_nonneg _), Int.toNat_of_nonneg ((eisenNormSq_pos_iff y).mpr hy).le]; linarith [hbd, eisenNormSq_nonneg sig.remainder, (eisenNormSq_pos_iff y).mpr hy]
    obtain ⟨g, u', v', hgy, hgr, hlin⟩ := ih _ hlt y sig.remainder rfl
    exact ⟨g, v', u' - v' * sig.quotient, hrec ▸ dvd_add (dvd_mul_of_dvd_right hgy _) hgr, hgy, by rw [hlin, show sig.remainder = x - sig.quotient * y by dsimp only [sig]; linear_combination hrec]; ring⟩
theorem isEisenPrimaryPrime_dvd_mul {π a b : EisenInt} (hπ : isEisenPrimaryPrime π) (hdvd : π ∣ a * b) : π ∣ a ∨ π ∣ b := by
  by_cases ha : π ∣ a; · exact Or.inl ha
  right; obtain ⟨g, u, v, hgπ, hga, hlin⟩ := eisen_bezout_aux (eisenNormSq a).toNat π a rfl
  have hg_ne : g ≠ 0 := fun h0 => (eisenNormSq_pos_iff π).mp (by linarith [hπ.2.1]) (by rw [h0, zero_dvd_iff] at hgπ; exact hgπ)
  have hdec := eisenPrimaryDecompose hg_ne; set g₁ := eisenPrimaryPart g
  have hg₁_ns : eisenNormSq g₁ = eisenNormSq g := by have := congrArg eisenNormSq hdec.2.2; rw [eisenNormSq_mul, hdec.1, one_mul] at this; exact this
  have hg1 : eisenNormSq g = 1 := by by_contra hne; have hg1_d : g₁ ∣ g := ⟨eisenPrimaryUnit g, (mul_comm _ g₁ ▸ hdec.2.2).symm⟩
                                     exact ha (dvd_trans ((hπ.2.2 g₁ hdec.2.1 (by rw [hg₁_ns]; exact Int.add_one_le_of_lt (lt_of_le_of_ne ((eisenNormSq_pos_iff g).mpr hg_ne) (Ne.symm hne))) (dvd_trans hg1_d hgπ)) ▸ hg1_d) hga)
  have huv : (u * eisenConj g) * π + (v * eisenConj g) * a = 1 := by rw [show (u * eisenConj g) * π + (v * eisenConj g) * a = (u * π + v * a) * eisenConj g by ring, ← hlin, eisen_mul_conj_eq', hg1]; rfl
  rcases hdvd with ⟨k, hk⟩; exact ⟨u * eisenConj g * b + v * eisenConj g * k, by linear_combination -b * huv + v * eisenConj g * hk⟩
def IsEisenPrimeList (α : EisenInt) (ps : List EisenInt) : Prop := (∀ π ∈ ps, isEisenPrimaryPrime π) ∧ ∃ u : EisenInt, eisenNormSq u = 1 ∧ α = u * ps.prod
private lemma exists_eisenPrimaryPrime_dvd_aux : ∀ (n : ℕ) (z : EisenInt), (eisenNormSq z).toNat = n → eisenInPrimaryS6 z → 2 ≤ eisenNormSq z → ∃ π : EisenInt, isEisenPrimaryPrime π ∧ π ∣ z := by
  intro n; induction n using Nat.strong_induction_on with | ind n ih =>
    intro z hn hzS hz2; by_cases hpr : isEisenPrimaryPrime z; · exact ⟨z, hpr, dvd_refl z⟩
    obtain ⟨δ, hδS, hδ2, _, hdvd⟩ := exists_eisen_squareCutoff_divisor_of_not_prime hzS hz2 hpr
    obtain ⟨π, hπ, hπδ⟩ := ih _ (by rw [← hn, ← Int.ofNat_lt, Int.toNat_of_nonneg (by linarith), Int.toNat_of_nonneg (by linarith)]; nlinarith) δ rfl hδS hδ2
    exact ⟨π, hπ, dvd_trans hπδ hdvd⟩
theorem exists_isEisenPrimeList : ∀ (n : ℕ) (α : EisenInt), (eisenNormSq α).toNat = n → 1 ≤ eisenNormSq α → ∃ ps : List EisenInt, IsEisenPrimeList α ps := by
  intro n; induction n using Nat.strong_induction_on with | ind n ih =>
    intro α hn hα1; rcases eq_or_lt_of_le hα1 with h1 | hgt1; · exact ⟨[], fun _ h => by simp at h, α, h1.symm, by simp⟩
    have hdec := eisenPrimaryDecompose ((eisenNormSq_pos_iff α).mp (by linarith))
    have hαp_ns : eisenNormSq (eisenPrimaryPart α) = eisenNormSq α := by have := congrArg eisenNormSq hdec.2.2; rw [eisenNormSq_mul, hdec.1, one_mul] at this; exact this
    obtain ⟨π, hπ, ⟨β, hβ⟩⟩ := exists_eisenPrimaryPrime_dvd_aux _ (eisenPrimaryPart α) rfl hdec.2.1 (hαp_ns ▸ hgt1)
    have hβ_ne : β ≠ 0 := fun h0 => (eisenNormSq_pos_iff (eisenPrimaryPart α)).mp (by linarith) (by rw [hβ, h0, mul_zero])
    have hns_β : eisenNormSq β < eisenNormSq α := by rw [← hαp_ns, hβ, eisenNormSq_mul]; nlinarith [hπ.2.1, (eisenNormSq_pos_iff β).mpr hβ_ne]
    have hlt_n : (eisenNormSq β).toNat < n := by rw [← hn, ← Int.ofNat_lt, Int.toNat_of_nonneg ((eisenNormSq_pos_iff β).mpr hβ_ne).le, Int.toNat_of_nonneg (by linarith [hα1])]; exact hns_β
    obtain ⟨ps, hps, u, hu, hβ_eq⟩ := ih _ hlt_n β rfl ((eisenNormSq_pos_iff β).mpr hβ_ne)
    exact ⟨π :: ps, fun q hq => (List.mem_cons.mp hq).elim (· ▸ hπ) (hps q), eisenPrimaryUnit α * u, by rw [eisenNormSq_mul, hdec.1, hu, mul_one], by (conv_lhs => rw [← hdec.2.2, hβ, hβ_eq]); rw [List.prod_cons]; ring⟩
def eisenPrimaryDivisorList (α : EisenInt) : List EisenInt :=
  let N := (eisenNormSq α).toNat
  ((List.range N).flatMap fun (i : ℕ) =>
    (List.range (N + 1)).map fun (j : ℕ) => (⟨(i : ℤ) + 1, (j : ℤ)⟩ : EisenInt)).filter
      (fun q => if isEisenPrimaryPrime q ∧ q ∣ α then true else false)
private lemma mem_eisenPrimaryDivisorList_iff {α q : EisenInt} (hα : α ≠ 0) :
    q ∈ eisenPrimaryDivisorList α ↔ isEisenPrimaryPrime q ∧ q ∣ α := by
  unfold eisenPrimaryDivisorList
  rw [List.mem_filter]
  constructor
  · rintro ⟨_, h⟩; exact (iteBool_eq_true _).mp h
  · rintro ⟨hq, hqd⟩
    have hle : eisenNormSq q ≤ eisenNormSq α := by
      rcases hqd with ⟨k, hk⟩; have hk_ne : k ≠ 0 := fun h0 => hα (by rw [hk, h0, mul_zero])
      have hk1 : 1 ≤ eisenNormSq k := (eisenNormSq_pos_iff k).mpr hk_ne
      have := congrArg eisenNormSq hk; rw [eisenNormSq_mul] at this; nlinarith [hq.2.1]
    have hre_le : q.re ≤ eisenNormSq q := by
      have h1 : 1 ≤ q.re - q.om := by linarith [hq.1.1]
      have hre0 : 0 ≤ q.re := by linarith [hq.1.2]
      unfold eisenNormSq; nlinarith [mul_self_nonneg q.om]
    refine ⟨?_, (iteBool_eq_true _).mpr ⟨hq, hqd⟩⟩
    rw [List.mem_flatMap]; refine ⟨(q.re - 1).toNat, List.mem_range.mpr ?_, ?_⟩
    · rw [← Int.ofNat_lt, Int.toNat_of_nonneg (by linarith [hq.1.1, hq.1.2]), Int.toNat_of_nonneg (eisenNormSq_nonneg α)]; linarith
    · rw [List.mem_map]; refine ⟨q.om.toNat, List.mem_range.mpr ?_, ?_⟩
      · rw [← Int.ofNat_lt, Int.toNat_of_nonneg hq.1.2, Nat.cast_add, Nat.cast_one, Int.toNat_of_nonneg (eisenNormSq_nonneg α)]; linarith [hq.1.1]
      · ext <;> [ (dsimp only; rw [Int.toNat_of_nonneg (by linarith [hq.1.1, hq.1.2] : 0 ≤ q.re - 1)]; ring); exact Int.toNat_of_nonneg hq.1.2 ]
def eisenDivExact (α π : EisenInt) : EisenInt :=
  let n := eisenNormSq π; let p := α * eisenConj π; ⟨p.re / n, p.om / n⟩
private lemma eisenDivExact_spec {α π : EisenInt} (hπ : π ≠ 0) (hd : π ∣ α) : α = π * eisenDivExact α π := by
  rcases hd with ⟨q, rfl⟩; have hn : eisenNormSq π ≠ 0 := ((eisenNormSq_pos_iff π).mpr hπ).ne'
  have hmul : (π * q) * eisenConj π = ⟨q.re * eisenNormSq π, q.om * eisenNormSq π⟩ := by
    rw [mul_comm π q, mul_assoc, eisen_mul_conj_eq']; ext <;> simp
  have hde : eisenDivExact (π * q) π = q := by unfold eisenDivExact; rw [hmul]; ext <;> simp [Int.mul_ediv_cancel _ hn]
  rw [hde]
def eisenFactorListFuel : ℕ → EisenInt → List EisenInt
  | 0, _ => []
  | fuel + 1, α =>
    if eisenNormSq α ≤ 1 then []
    else match eisenPrimaryDivisorList α with
      | [] => []
      | π :: _ => π :: eisenFactorListFuel fuel (eisenDivExact α π)
private lemma eisenFactorListFuel_spec : ∀ (fuel : ℕ) (α : EisenInt),
    1 ≤ eisenNormSq α → (eisenNormSq α).toNat ≤ fuel → IsEisenPrimeList α (eisenFactorListFuel fuel α)
  | 0, α, h1, hle => by exfalso; rw [← Int.ofNat_le, Nat.cast_zero, Int.toNat_of_nonneg (by linarith)] at hle; linarith
  | fuel + 1, α, h1, hle => by
    unfold eisenFactorListFuel; by_cases hle1 : eisenNormSq α ≤ 1
    · rw [ite_eq_left hle1]; exact ⟨fun _ hm => by simp at hm, α, le_antisymm hle1 h1, by simp⟩
    · rw [ite_eq_right hle1]; have hα2 : 2 ≤ eisenNormSq α := Int.add_one_le_of_lt (not_le.mp hle1)
      have hα_ne : α ≠ 0 := (eisenNormSq_pos_iff α).mp (by linarith)
      have hdec := eisenPrimaryDecompose hα_ne
      have hαp_ns : eisenNormSq (eisenPrimaryPart α) = eisenNormSq α := by have := congrArg eisenNormSq hdec.2.2; rw [eisenNormSq_mul, hdec.1, one_mul] at this; exact this
      obtain ⟨π₀, hπ₀, hπ₀d⟩ := exists_eisenPrimaryPrime_dvd_aux _ (eisenPrimaryPart α) rfl hdec.2.1 (hαp_ns ▸ hα2)
      have hπ₀_α : π₀ ∣ α := dvd_trans hπ₀d ⟨eisenPrimaryUnit α, by rw [mul_comm]; exact hdec.2.2.symm⟩
      have hne_list : eisenPrimaryDivisorList α ≠ [] := fun hemp => by
        have hm := (mem_eisenPrimaryDivisorList_iff hα_ne).mpr ⟨hπ₀, hπ₀_α⟩; rw [hemp] at hm; simp at hm
      cases hlst : eisenPrimaryDivisorList α with
      | nil => exact absurd hlst hne_list
      | cons π _ =>
        obtain ⟨hπ_pr, hπ_dvd⟩ := (mem_eisenPrimaryDivisorList_iff hα_ne).mp (hlst ▸ List.mem_cons_self)
        have hπ_ne : π ≠ 0 := (eisenNormSq_pos_iff π).mp (by linarith [hπ_pr.2.1])
        set β := eisenDivExact α π; have hα_eq : α = π * β := eisenDivExact_spec hπ_ne hπ_dvd
        have hβ_ne : β ≠ 0 := fun h0 => hα_ne (by rw [hα_eq, h0, mul_zero])
        have hβ_pos : 1 ≤ eisenNormSq β := (eisenNormSq_pos_iff β).mpr hβ_ne
        have hlt_ns : eisenNormSq β < eisenNormSq α := by rw [hα_eq, eisenNormSq_mul]; nlinarith [hπ_pr.2.1]
        have hlt_nat : (eisenNormSq β).toNat < (eisenNormSq α).toNat := by
          rw [← Int.ofNat_lt, Int.toNat_of_nonneg (by linarith), Int.toNat_of_nonneg (by linarith)]; exact hlt_ns
        obtain ⟨hps, u, hu, hβ_eq⟩ := eisenFactorListFuel_spec fuel β hβ_pos (Nat.le_of_lt_succ (lt_of_lt_of_le hlt_nat hle))
        refine ⟨fun q hq => (List.mem_cons.mp hq).elim (· ▸ hπ_pr) (hps q), u, hu, ?_⟩
        conv_lhs => rw [hα_eq, hβ_eq]
        rw [List.prod_cons]; ring
def eisenFactorListExec (α : EisenInt) : List EisenInt :=
  eisenFactorListFuel (eisenNormSq α).toNat α
private lemma eisenFactorListExec_spec {α : EisenInt} (hα : α ≠ 0) : IsEisenPrimeList α (eisenFactorListExec α) :=
  eisenFactorListFuel_spec _ α ((eisenNormSq_pos_iff α).mpr hα) le_rfl
def eisenBigOmega (α : EisenInt) : ℕ := if α = 0 then 0 else (eisenFactorListExec α).length
def eisenSixthTurnRotor (α : EisenInt) : EisenInt := eisenZeta6 ^ eisenBigOmega α
theorem eisenBigOmega_eq_length {α : EisenInt} {ps : List EisenInt} (hα : α ≠ 0) (hps : IsEisenPrimeList α ps) : eisenBigOmega α = ps.length := by
  unfold eisenBigOmega; rw [ite_eq_right hα]
  obtain ⟨hs1, u₁, hu₁, h1⟩ := eisenFactorListExec_spec hα
  obtain ⟨u₂, hu₂, h2⟩ := hps.2
  exact ring_primeList_length_unique eisenNormSq eisenNormSq_mul (by simp [eisenNormSq]) (by simp [eisenNormSq]) eisenNormSq_pos_iff isEisenPrimaryPrime (fun _ h => h.2.1)
    (fun _ _ _ h => isEisenPrimaryPrime_dvd_mul h) (fun _ _ hp hq hd => hq.2.2 _ hp.1 hp.2.1 hd) eisenConj (fun u hu => by rw [eisen_mul_conj_eq', hu]; rfl) _ ps u₁ u₂ hu₁ hu₂ hs1 hps.1 (h1.symm.trans h2)
theorem eisenBigOmega_prime {π : EisenInt} (hπ : isEisenPrimaryPrime π) : eisenBigOmega π = 1 :=
  eisenBigOmega_eq_length (ps := [π]) ((eisenNormSq_pos_iff π).mp (by linarith [hπ.2.1])) ⟨fun q h => by rw [List.mem_singleton.mp h]; exact hπ, 1, by simp [eisenNormSq], by simp⟩
theorem eisenBigOmega_unit_mul {u α : EisenInt} (hu : eisenNormSq u = 1) (hα : α ≠ 0) : eisenBigOmega (u * α) = eisenBigOmega α := by
  have hc := eisenFactorListExec_spec hα
  obtain ⟨u₀, hu₀, hce⟩ := hc.2
  exact (eisenBigOmega_eq_length (mul_ne_zero ((eisenNormSq_pos_iff u).mp (by linarith)) hα) ⟨hc.1, u * u₀, by rw [eisenNormSq_mul, hu, hu₀, mul_one], by (conv_lhs => rw [hce]); ring⟩).trans (eisenBigOmega_eq_length hα hc).symm
theorem eisenBigOmega_mul {α β : EisenInt} (hα : α ≠ 0) (hβ : β ≠ 0) : eisenBigOmega (α * β) = eisenBigOmega α + eisenBigOmega β := by
  have h1 := eisenFactorListExec_spec hα; have h2 := eisenFactorListExec_spec hβ
  obtain ⟨u₁, hu₁, h1e⟩ := h1.2; obtain ⟨u₂, hu₂, h2e⟩ := h2.2
  refine (eisenBigOmega_eq_length (mul_ne_zero hα hβ) ⟨fun q hq => (List.mem_append.mp hq).elim (h1.1 q) (h2.1 q), u₁ * u₂,
    by rw [eisenNormSq_mul, hu₁, hu₂, mul_one], by (conv_lhs => rw [h1e, h2e]); rw [List.prod_append]; ring⟩).trans ?_
  rw [List.length_append, ← eisenBigOmega_eq_length hα h1, ← eisenBigOmega_eq_length hβ h2]
theorem eisenBigOmega_S6_mul_additive {α β : EisenInt} (hα : eisenInPrimaryS6 α) (hβ : eisenInPrimaryS6 β) :
    eisenBigOmega (eisenPrimaryPart (α * β)) = eisenBigOmega α + eisenBigOmega β ∧ eisenSixthTurnRotor (eisenPrimaryPart (α * β)) = eisenSixthTurnRotor α * eisenSixthTurnRotor β := by
  have hα_ne : α ≠ 0 := fun h0 => by have := hα.1; rw [h0] at this; simp at this
  have hβ_ne : β ≠ 0 := fun h0 => by have := hβ.1; rw [h0] at this; simp at this
  have hdec := eisenPrimaryDecompose (mul_ne_zero hα_ne hβ_ne)
  have hbo : eisenBigOmega (eisenPrimaryPart (α * β)) = eisenBigOmega α + eisenBigOmega β := by rw [← eisenBigOmega_unit_mul hdec.1 (fun h0 => mul_ne_zero hα_ne hβ_ne (by rw [← hdec.2.2, h0, mul_zero])), hdec.2.2, eisenBigOmega_mul hα_ne hβ_ne]
  exact ⟨hbo, by unfold eisenSixthTurnRotor; rw [hbo, pow_add]⟩

-- SECTION 3: D = 23 PARITY ROTOR, REAL-AXIS CHARACTER LOCKS & 2D V4-L01
def bigOmega1Mod4 (n : ℕ) : ℕ := weightedPrimeSum (fun p => if p % 4 = 1 then 1 else 0) n
def chi23Int (x : ℤ) : ℤ := if x % 23 = 0 then 0 else if ((x % 23) ^ 11) % 23 = 1 then 1 else -1
def d23Omega (n : ℕ) : ℕ := weightedPrimeSum (fun p => if chi23Int (p : ℤ) = 1 then 2 else 1) n
def d23IdealParityRotor (m : ℕ) : ℤ := (-1 : ℤ) ^ m
def d23IdealListParityRotor (fs : List (IdealHNF 23)) : ℤ := (-1 : ℤ) ^ fs.length

private lemma odd_prime_gauss_locks {p : ℕ} (hp : Nat.Prime p) (hodd : p % 2 = 1) :
    gaussBigOmega ⟨(p : ℤ), 0⟩ = bigOmega5UP p + bigOmega1Mod4 p ∧ (-1 : ℤ) ^ gaussBigOmega ⟨(p : ℤ), 0⟩ = chi4Int (p : ℤ) := by
  have hp4 : p % 4 = 1 ∨ p % 4 = 3 := by
    have h2 : p % 2 = (p % 4) % 2 := by conv_lhs => rw [← Nat.div_add_mod p 4, show 4 * (p / 4) + p % 4 = p % 4 + 2 * (2 * (p / 4)) by ring, Nat.add_mul_mod_self_left]
    rw [hodd] at h2; match hm : p % 4 with | 0 => rw [hm] at h2; norm_num at h2 | 1 => exact Or.inl rfl | 2 => rw [hm] at h2; norm_num at h2 | 3 => exact Or.inr rfl | k + 4 => have := Nat.mod_lt p (by norm_num : 0 < 4); rw [hm] at this; linarith
  have hbo5 : bigOmega5UP p = 1 := by unfold bigOmega5UP Topologies.Domains.ExactExponentDomains_PrimeEx.bigOmega; rw [support_prime_eq_singleton hp, Finset.sum_singleton, eDepthExec_prime_self hp]
  rcases hp4 with hp1 | hp3
  · have hb1 : bigOmega1Mod4 p = 1 := by unfold bigOmega1Mod4 weightedPrimeSum; rw [support_prime_eq_singleton hp, Finset.sum_singleton]; dsimp only; rw [ite_eq_left hp1, eDepthExec_prime_self hp, one_mul]
    obtain ⟨π, hπ, hπ_ns⟩ := fermat_two_squares_of_prime_mod4_eq1 hp hp1
    have hπc_ne : gaussConj π ≠ 0 := fun h0 => by have h := congrArg gaussNormSq h0; rw [show gaussNormSq (gaussConj π) = gaussNormSq π by unfold gaussNormSq gaussConj; ring, hπ_ns] at h; simp [gaussNormSq] at h; linarith [hp.pos]
    have hdec := gaussPrimaryDecompose hπc_ne; set π' := gaussPrimaryPart (gaussConj π)
    have hπ'_ns : gaussNormSq π' = (p : ℤ) := by have h := congrArg gaussNormSq hdec.2.2; rw [gaussNormSq_mul, hdec.1, one_mul] at h; rw [h, show gaussNormSq (gaussConj π) = gaussNormSq π by unfold gaussNormSq gaussConj; ring, hπ_ns]
    have hπ' := ringPrime_of_normSq_prime gaussNormSq gaussInPrimaryQ1 isGaussPrimaryPrime gaussNormSq_mul gaussNormSq_nonneg gaussPrime_iff_squareCutoff hdec.2.1 hp hπ'_ns
    have hp_eq : (⟨(p : ℤ), 0⟩ : GaussInt) = gaussPrimaryUnit (gaussConj π) * (π * π') := by
      have hmc : π * gaussConj π = ⟨gaussNormSq π, 0⟩ := GaussInt.ext (by simp [gaussConj, gaussNormSq]) (by simp [gaussConj]; ring)
      (conv_lhs => rw [← hπ_ns, ← hmc, ← hdec.2.2]); ring
    rw [hp_eq, gaussBigOmega_unit_mul hdec.1 (mul_ne_zero ((gaussNormSq_pos_iff π).mp (by linarith [hπ.2.1])) ((gaussNormSq_pos_iff π').mp (by linarith [hπ'.2.1]))),
        gaussBigOmega_mul ((gaussNormSq_pos_iff π).mp (by linarith [hπ.2.1])) ((gaussNormSq_pos_iff π').mp (by linarith [hπ'.2.1])), gaussBigOmega_prime hπ, gaussBigOmega_prime hπ', hbo5, hb1]
    exact ⟨rfl, by rw [chi4Int_natCast, ite_eq_right (by linarith [hodd] : p % 2 ≠ 0), ite_eq_left hp1]; norm_num⟩
  · have hb1 : bigOmega1Mod4 p = 0 := by unfold bigOmega1Mod4 weightedPrimeSum; rw [support_prime_eq_singleton hp, Finset.sum_singleton]; dsimp only; rw [ite_eq_right (by linarith [hp3] : p % 4 ≠ 1), zero_mul]
    have hpr : isGaussPrimaryPrime ⟨(p : ℤ), 0⟩ := by
      rw [gaussPrime_iff_squareCutoff ⟨Int.natCast_pos.mpr hp.pos, le_rfl⟩ (by unfold gaussNormSq; nlinarith [hp.two_le])]; intro δ _ hδ2 hsq hdvd
      have hp0 : gaussNormSq ⟨(p : ℤ), 0⟩ = (p : ℤ) * (p : ℤ) := by simp [gaussNormSq]
      have hns := ring_dvd_prime_sq_eq_prime gaussNormSq gaussNormSq_mul gaussNormSq_nonneg hp hp0 hδ2 (by rwa [hp0] at hsq) hdvd
      exact rational_to_imaginary_omega2_and_inert_witnesses.2.2.2 p hp3 δ.re δ.im (by unfold gaussNormSq at hns; simpa [sq] using hns)
    rw [gaussBigOmega_prime hpr, hbo5, hb1]; exact ⟨rfl, by rw [chi4Int_natCast, ite_eq_right (by linarith [hodd] : p % 2 ≠ 0), ite_eq_right (by linarith [hp3] : p % 4 ≠ 1)]; norm_num⟩
private lemma chi4Int_mul_odd {a b : ℤ} (ha : a % 2 = 1) (hb : b % 2 = 1) : chi4Int (a * b) = chi4Int a * chi4Int b := by
  have hcases : ∀ x : ℤ, x % 2 = 1 → x % 4 = 1 ∨ x % 4 = 3 := fun x hx => by
    have h4 : 0 ≤ x % 4 ∧ x % 4 < 4 := ⟨Int.emod_nonneg x (by norm_num), Int.emod_lt_of_pos x (by norm_num)⟩
    have h12 : x % 2 = (x % 4) % 2 := by conv_lhs => rw [← Int.mul_ediv_add_emod x 4, show 4 * (x / 4) + x % 4 = x % 4 + (2 * (x / 4)) * 2 by ring, Int.add_mul_emod_self_right]
    rw [hx] at h12; rcases eq_or_lt_of_le h4.1 with h0 | hp; · rw [← h0] at h12; norm_num at h12
    · have hge1 := Int.add_one_le_of_lt hp; by_cases h1 : x % 4 = 1; · exact Or.inl h1
      by_cases h2 : x % 4 = 2; · rw [h2] at h12; norm_num at h12
      exact Or.inr (by linarith [Int.add_one_le_of_lt (lt_of_le_of_ne (Int.add_one_le_of_lt (lt_of_le_of_ne hge1 (Ne.symm h1))) (Ne.symm h2))])
  have hstep : ∀ u v ru rv : ℤ, u % 4 = ru → (ru = 1 ∨ ru = 3) → v % 4 = rv → (rv = 1 ∨ rv = 3) → chi4Int (u * v) = chi4Int u * chi4Int v := fun u v ru rv hu hru hv hrv => by
    have hel : ∀ z r : ℤ, z % 4 = r → (r = 1 ∨ r = 3) → z % 2 = 1 := fun z r hz hr => by have hm2 := Int.emod_emod_of_dvd z (by norm_num : (2 : ℤ) ∣ 4); rw [hz] at hm2; rcases hr with rfl | rfl <;> norm_num at hm2 <;> exact hm2.symm
    rcases hru with rfl | rfl <;> rcases hrv with rfl | rfl
    · have hm4 : (u * v) % 4 = 1 := by rw [Int.mul_emod, hu, hv]; norm_num
      have hm2 := hel _ _ hm4 (Or.inl rfl); have hu2 := hel _ _ hu (Or.inl rfl); have hv2 := hel _ _ hv (Or.inl rfl); unfold chi4Int; rw [ite_eq_right (by linarith : (u * v) % 2 ≠ 0), ite_eq_right (by linarith : u % 2 ≠ 0), ite_eq_right (by linarith : v % 2 ≠ 0), hm4, hu, hv]; norm_num
    · have hm4 : (u * v) % 4 = 3 := by rw [Int.mul_emod, hu, hv]; norm_num
      have hm2 := hel _ _ hm4 (Or.inr rfl); have hu2 := hel _ _ hu (Or.inl rfl); have hv2 := hel _ _ hv (Or.inr rfl); unfold chi4Int; rw [ite_eq_right (by linarith : (u * v) % 2 ≠ 0), ite_eq_right (by linarith : u % 2 ≠ 0), ite_eq_right (by linarith : v % 2 ≠ 0), hm4, hu, hv]; norm_num
    · have hm4 : (u * v) % 4 = 3 := by rw [Int.mul_emod, hu, hv]; norm_num
      have hm2 := hel _ _ hm4 (Or.inr rfl); have hu2 := hel _ _ hu (Or.inr rfl); have hv2 := hel _ _ hv (Or.inl rfl); unfold chi4Int; rw [ite_eq_right (by linarith : (u * v) % 2 ≠ 0), ite_eq_right (by linarith : u % 2 ≠ 0), ite_eq_right (by linarith : v % 2 ≠ 0), hm4, hu, hv]; norm_num
    · have hm4 : (u * v) % 4 = 1 := by rw [Int.mul_emod, hu, hv]; norm_num
      have hm2 := hel _ _ hm4 (Or.inl rfl); have hu2 := hel _ _ hu (Or.inr rfl); have hv2 := hel _ _ hv (Or.inr rfl); unfold chi4Int; rw [ite_eq_right (by linarith : (u * v) % 2 ≠ 0), ite_eq_right (by linarith : u % 2 ≠ 0), ite_eq_right (by linarith : v % 2 ≠ 0), hm4, hu, hv]; norm_num
  rcases hcases a ha with ha1 | ha3 <;> rcases hcases b hb with hb1 | hb3 <;> exact hstep a b _ _ (by assumption) (by simp) (by assumption) (by simp)
theorem gaussRotor_realAxis_chi4_and_1mod4_lock : ∀ (n : ℕ), 1 ≤ n → n % 2 = 1 →
    gaussBigOmega ⟨(n : ℤ), 0⟩ = bigOmega5UP n + bigOmega1Mod4 n ∧ gaussQuarterTurnRotor ⟨(n : ℤ), 0⟩ = omegaQuarterTurnRotor (bigOmega5UP n) * gaussI ^ bigOmega1Mod4 n ∧
    gaussQuarterTurnRotor ⟨(n : ℤ), 0⟩ ^ 2 = ⟨(-1 : ℤ) ^ gaussBigOmega ⟨(n : ℤ), 0⟩, 0⟩ ∧ gaussQuarterTurnRotor ⟨(n : ℤ), 0⟩ ^ 2 = ⟨chi4Int (n : ℤ), 0⟩ := by
  intro n; induction n using Nat.strong_induction_on with | ind n ih =>
    intro hn hodd; have hsq_eq : gaussQuarterTurnRotor ⟨(n : ℤ), 0⟩ ^ 2 = ⟨(-1 : ℤ) ^ gaussBigOmega ⟨(n : ℤ), 0⟩, 0⟩ := by rw [pow_two]; exact (omegaQuarterTurnRotor_sq_eq_liouville_and_mod4 (gaussBigOmega ⟨(n : ℤ), 0⟩)).1
    rcases eq_or_lt_of_le hn with rfl | hn2
    · have h1eq : (⟨((1 : ℕ) : ℤ), 0⟩ : GaussInt) = 1 := by simp only [Nat.cast_one]; rfl
      have hbg : gaussBigOmega (1 : GaussInt) = 0 := gaussBigOmega_unit (by simp [gaussNormSq] : gaussNormSq (1 : GaussInt) = 1)
      have h5 : bigOmega5UP 1 = 0 := by unfold bigOmega5UP Topologies.Domains.ExactExponentDomains_PrimeEx.bigOmega; simp [primeDivisorSupport]
      have h1 : bigOmega1Mod4 1 = 0 := by unfold bigOmega1Mod4 weightedPrimeSum; simp [primeDivisorSupport]
      rw [h1eq] at hsq_eq ⊢; exact ⟨by rw [hbg, h5, h1], by unfold gaussQuarterTurnRotor omegaQuarterTurnRotor; rw [hbg, h5, h1]; simp, hsq_eq, by rw [hsq_eq, hbg]; norm_num [chi4Int]⟩
    · set p := n.minFac; set m := n / p; have hp := Nat.minFac_prime (by linarith); have hpm : p * m = n := Nat.mul_div_cancel' (Nat.minFac_dvd n)
      have hm1 : 1 ≤ m := Nat.div_pos (Nat.minFac_le (by linarith)) hp.pos
      have hp_odd : p % 2 = 1 := (Nat.mod_two_eq_zero_or_one p).elim (fun h0 => False.elim (by have := congrArg (· % 2) hpm; rw [Nat.mul_mod, h0, zero_mul, Nat.zero_mod, hodd] at this; norm_num at this)) id
      have hm_odd : m % 2 = 1 := (Nat.mod_two_eq_zero_or_one m).elim (fun h0 => False.elim (by have := congrArg (· % 2) hpm; rw [Nat.mul_mod, h0, mul_zero, Nat.zero_mod, hodd] at this; norm_num at this)) id
      obtain ⟨ih_bo, _, _, ih_c4⟩ := ih m (Nat.div_lt_self (by linarith) hp.two_le) hm1 hm_odd; obtain ⟨hp_bo, hp_c4⟩ := odd_prime_gauss_locks hp hp_odd
      have hne : ∀ k : ℕ, 1 ≤ k → (⟨(k : ℤ), 0⟩ : GaussInt) ≠ 0 := fun k hk h0 => by have := congrArg GaussInt.re h0; change (k : ℤ) = 0 at this; linarith
      have hn_eq : (⟨(n : ℤ), 0⟩ : GaussInt) = ⟨(p : ℤ), 0⟩ * ⟨(m : ℤ), 0⟩ := by (conv_lhs => rw [← hpm]); ext <;> simp [Nat.cast_mul]
      have hbo : gaussBigOmega ⟨(n : ℤ), 0⟩ = bigOmega5UP n + bigOmega1Mod4 n := by rw [hn_eq, gaussBigOmega_mul (hne p hp.pos) (hne m hm1), hp_bo, ih_bo]; (conv_rhs => rw [← hpm]); unfold bigOmega1Mod4; rw [bigOmega5UP_mul hp.pos hm1, weightedPrimeSum_mul _ hp.pos hm1]; ring
      change omegaQuarterTurnRotor (gaussBigOmega ⟨(m : ℤ), 0⟩) ^ 2 = ⟨chi4Int (m : ℤ), 0⟩ at ih_c4; rw [pow_two, (omegaQuarterTurnRotor_sq_eq_liouville_and_mod4 _).1] at ih_c4
      have hm_c4 : (-1 : ℤ) ^ gaussBigOmega ⟨(m : ℤ), 0⟩ = chi4Int (m : ℤ) := congrArg GaussInt.re ih_c4
      have hc4_n : (-1 : ℤ) ^ gaussBigOmega ⟨(n : ℤ), 0⟩ = chi4Int (n : ℤ) := by rw [hn_eq, gaussBigOmega_mul (hne p hp.pos) (hne m hm1), pow_add, hp_c4, hm_c4, ← chi4Int_mul_odd (by exact_mod_cast hp_odd) (by exact_mod_cast hm_odd), ← Nat.cast_mul, hpm]
      exact ⟨hbo, by unfold gaussQuarterTurnRotor omegaQuarterTurnRotor; rw [hbo, pow_add], hsq_eq, by rw [hsq_eq, hc4_n]⟩
private lemma eisen_prime_splitting_mod3 {p : ℕ} (hp : Nat.Prime p) (hp3 : p % 3 = 1 ∨ p % 3 = 2) : (-1 : ℤ) ^ eisenBigOmega ⟨(p : ℤ), 0⟩ = chi3Int (p : ℤ) := by
  rcases hp3 with hp1 | hp2
  · have : Fact p.Prime := ⟨hp⟩
    have hp_ge4 : 4 ≤ p := (eq_or_lt_of_le hp.two_le).elim (fun h2 => False.elim (by rw [← h2] at hp1; norm_num at hp1)) fun h3 => by by_contra hlt; have hp3' : p = 3 := (by linarith); subst hp3'; norm_num at hp1
    set m := (p - 1) / 3
    have hm_eq : p - 1 = 3 * m := by have hdiv := Nat.div_add_mod p 3; rw [hp1] at hdiv; have hp1eq : p - 1 = 3 * (p / 3) := Nat.sub_eq_of_eq_add (by linarith); dsimp only [m]; rw [hp1eq, Nat.mul_div_right _ (by norm_num)]
    have hm1 : 1 ≤ m := Nat.div_pos (Nat.le_sub_of_add_le (by linarith : 1 + 3 ≤ p)) (by norm_num)
    have hnot_all : ¬ ∀ x : (ZMod p)ˣ, x ^ m = 1 := mt (FiniteField.forall_pow_eq_one_iff (ZMod p) m).mp (by rw [ZMod.card p, hm_eq]; intro hd; linarith [Nat.le_of_dvd hm1 hd])
    have hne : (Finset.univ.filter (fun x : (ZMod p)ˣ => x ^ m ≠ 1)).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]; intro hemp; apply hnot_all; intro x
      by_contra hne1; have hm : x ∈ Finset.univ.filter (fun x : (ZMod p)ˣ => x ^ m ≠ 1) := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hne1⟩
      rw [hemp] at hm; simp at hm
    obtain ⟨y, hy⟩ := hne; rw [Finset.mem_filter] at hy; replace hy := hy.2; set u : ZMod p := (y : ZMod p) ^ m
    have hu3 : u ^ 3 = 1 := by dsimp only [u]; rw [← pow_mul, mul_comm m 3, ← hm_eq]; exact congrArg Units.val (ZMod.units_pow_card_sub_one_eq_one p y)
    have hmin : u ^ 2 + u + 1 = 0 := (mul_eq_zero.mp (by rw [show (u - 1) * (u ^ 2 + u + 1) = u ^ 3 - 1 by ring, hu3, sub_self])).resolve_left (sub_ne_zero.mpr (fun h => hy (Units.ext (by push_cast; exact h))))
    set x : ℤ := (u.val : ℤ); have hx_dvd : (p : ℤ) ∣ x * x + x + 1 := by rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast [x]; rw [ZMod.natCast_zmod_val]; simpa [pow_two] using hmin
    have hnot_pr : ¬ isEisenPrimaryPrime ⟨(p : ℤ), 0⟩ := fun hpr => by
      have hd : (⟨(p : ℤ), 0⟩ : EisenInt) ∣ ⟨x, -1⟩ * eisenConj ⟨x, -1⟩ := by rcases hx_dvd with ⟨k, hk⟩; rw [eisen_mul_conj_eq']; exact ⟨⟨k, 0⟩, by ext <;> simp [eisenNormSq, hk]⟩
      have hp2Z : (2 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp.two_le
      rcases isEisenPrimaryPrime_dvd_mul hpr hd with ⟨q, hq⟩ | ⟨q, hq⟩
      · have ho := congrArg EisenInt.om hq; simp at ho; have hle1 : (p : ℤ) ≤ 1 := Int.le_of_dvd one_pos ⟨-q.om, by linarith⟩; linarith
      · have ho := congrArg EisenInt.om hq; simp [eisenConj] at ho; have hle1 : (p : ℤ) ≤ 1 := Int.le_of_dvd one_pos ⟨q.om, ho⟩; linarith
    obtain ⟨π, hπS, hπ2, hπsq, hdvd⟩ := exists_eisen_squareCutoff_divisor_of_not_prime ⟨Int.natCast_pos.mpr hp.pos, le_rfl⟩ (by unfold eisenNormSq; nlinarith [hp.two_le]) hnot_pr
    have hp0 : eisenNormSq ⟨(p : ℤ), 0⟩ = (p : ℤ) * (p : ℤ) := by unfold eisenNormSq; ring
    have hns := ring_dvd_prime_sq_eq_prime eisenNormSq eisenNormSq_mul eisenNormSq_nonneg hp hp0 hπ2 (by rwa [hp0] at hπsq) hdvd
    have hπ := ringPrime_of_normSq_prime eisenNormSq eisenInPrimaryS6 isEisenPrimaryPrime eisenNormSq_mul eisenNormSq_nonneg eisenPrime_iff_squareCutoff hπS hp hns
    have hπc_ne : eisenConj π ≠ 0 := fun h0 => by have h := congrArg eisenNormSq h0; rw [show eisenNormSq (eisenConj π) = eisenNormSq π by unfold eisenNormSq eisenConj; ring, hns] at h; simp [eisenNormSq] at h; linarith [hp.pos]
    have hdec := eisenPrimaryDecompose hπc_ne; set π' := eisenPrimaryPart (eisenConj π)
    have hπ'_ns : eisenNormSq π' = (p : ℤ) := by have h := congrArg eisenNormSq hdec.2.2; rw [eisenNormSq_mul, hdec.1, one_mul] at h; rw [h, show eisenNormSq (eisenConj π) = eisenNormSq π by unfold eisenNormSq eisenConj; ring, hns]
    have hπ' := ringPrime_of_normSq_prime eisenNormSq eisenInPrimaryS6 isEisenPrimaryPrime eisenNormSq_mul eisenNormSq_nonneg eisenPrime_iff_squareCutoff hdec.2.1 hp hπ'_ns
    have hp_eq : (⟨(p : ℤ), 0⟩ : EisenInt) = eisenPrimaryUnit (eisenConj π) * (π * π') := by (conv_lhs => rw [← hns, ← eisen_mul_conj_eq', ← hdec.2.2]); ring
    rw [hp_eq, eisenBigOmega_unit_mul hdec.1 (mul_ne_zero ((eisenNormSq_pos_iff π).mp (by linarith [hπ.2.1])) ((eisenNormSq_pos_iff π').mp (by linarith [hπ'.2.1]))),
        eisenBigOmega_mul ((eisenNormSq_pos_iff π).mp (by linarith [hπ.2.1])) ((eisenNormSq_pos_iff π').mp (by linarith [hπ'.2.1])), eisenBigOmega_prime hπ, eisenBigOmega_prime hπ']
    unfold chi3Int; have h1' : ((p : ℤ) % 3) = 1 := (by exact_mod_cast hp1); have h0' : (p : ℤ) % 3 ≠ 0 := (by linarith); rw [ite_eq_right h0', ite_eq_left h1']; norm_num
  · have hpr : isEisenPrimaryPrime ⟨(p : ℤ), 0⟩ := by
      rw [eisenPrime_iff_squareCutoff (α := ⟨(p : ℤ), 0⟩) ⟨Int.natCast_pos.mpr hp.pos, le_rfl⟩ (by unfold eisenNormSq; nlinarith [hp.two_le])]; intro δ _ hδ2 hsq hdvd
      have hp0 : eisenNormSq ⟨(p : ℤ), 0⟩ = (p : ℤ) * (p : ℤ) := by unfold eisenNormSq; ring
      have hns := ring_dvd_prime_sq_eq_prime eisenNormSq eisenNormSq_mul eisenNormSq_nonneg hp hp0 hδ2 (by rwa [hp0] at hsq) hdvd; unfold eisenNormSq at hns
      have hmod : ((2 * δ.re - δ.om) ^ 2) % 3 = 2 := by rw [show (2 * δ.re - δ.om) ^ 2 = 4 * (p : ℤ) + (-(δ.om ^ 2)) * 3 by linarith, Int.add_mul_emod_self_right, Int.mul_emod, show ((p : ℤ) % 3) = 2 by exact_mod_cast hp2]; norm_num
      set r := (2 * δ.re - δ.om) % 3; have hsq_mod : (r * r) % 3 = 2 := by dsimp only [r]; rw [← Int.mul_emod, ← pow_two]; exact hmod
      have hr_bd : 0 ≤ r ∧ r < 3 := ⟨Int.emod_nonneg (2 * δ.re - δ.om) (by norm_num), Int.emod_lt_of_pos (2 * δ.re - δ.om) (by norm_num)⟩
      rcases eq_or_lt_of_le hr_bd.1 with h0 | hpos; · rw [← h0] at hsq_mod; norm_num at hsq_mod
      · rcases eq_or_lt_of_le (Int.add_one_le_of_lt hpos) with h1 | hgt1; · rw [← h1] at hsq_mod; norm_num at hsq_mod
        · rw [show r = 2 by linarith [Int.add_one_le_of_lt hgt1]] at hsq_mod; norm_num at hsq_mod
    rw [eisenBigOmega_prime hpr]; unfold chi3Int; have h2' : ((p : ℤ) % 3) = 2 := (by exact_mod_cast hp2); have h0' : (p : ℤ) % 3 ≠ 0 := (by linarith); have h1' : (p : ℤ) % 3 ≠ 1 := (by linarith); rw [ite_eq_right h0', ite_eq_right h1']; norm_num

private lemma chi3Int_mul (a b : ℤ) : chi3Int (a * b) = chi3Int a * chi3Int b := by
  have hcases : ∀ x : ℤ, x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := fun x => by
    have h0 := Int.emod_nonneg x (by norm_num : (3 : ℤ) ≠ 0); have h3 := Int.emod_lt_of_pos x (by norm_num : (0 : ℤ) < 3)
    by_cases hx0 : x % 3 = 0; · exact Or.inl hx0
    · have h1 := Int.add_one_le_of_lt (lt_of_le_of_ne h0 (Ne.symm hx0)); by_cases hx1 : x % 3 = 1; · exact Or.inr (Or.inl hx1)
      · exact Or.inr (Or.inr (by linarith [Int.add_one_le_of_lt (lt_of_le_of_ne h1 (Ne.symm hx1))]))
  rcases hcases a with ha | ha | ha <;> rcases hcases b with hb | hb | hb <;>
    (have hm : (a * b) % 3 = (a % 3 * (b % 3)) % 3 := Int.mul_emod a b 3; rw [ha, hb] at hm; simp only [chi3Int, ha, hb, hm]; norm_num)
theorem eisenRotor_realAxis_chi3_lock : ∀ (n : ℕ), 1 ≤ n → ¬ (3 ∣ n) →
    eisenSixthTurnRotor ⟨(n : ℤ), 0⟩ ^ 3 = ⟨(-1 : ℤ) ^ eisenBigOmega ⟨(n : ℤ), 0⟩, 0⟩ ∧ eisenSixthTurnRotor ⟨(n : ℤ), 0⟩ ^ 3 = ⟨chi3Int (n : ℤ), 0⟩ := by
  intro n; induction n using Nat.strong_induction_on with | ind n ih =>
    intro hn hnd3; have hcube : ∀ m : ℕ, (eisenZeta6 ^ m) ^ 3 = ⟨(-1 : ℤ) ^ m, 0⟩ := fun m => by
      have hz3 : eisenZeta6 ^ 3 = (-1 : EisenInt) := by ext <;> simp [eisenZeta6, pow_three]
      rw [← pow_mul, mul_comm, pow_mul, hz3]; induction m with | zero => ext <;> simp | succ k ihk => rw [pow_succ, ihk, pow_succ]; ext <;> simp
    have hsq_eq : eisenSixthTurnRotor ⟨(n : ℤ), 0⟩ ^ 3 = ⟨(-1 : ℤ) ^ eisenBigOmega ⟨(n : ℤ), 0⟩, 0⟩ := hcube _
    rcases eq_or_lt_of_le hn with rfl | hn2
    · have h1eq : (⟨((1 : ℕ) : ℤ), 0⟩ : EisenInt) = 1 := by simp only [Nat.cast_one]; rfl
      have hbg1 : eisenBigOmega (1 : EisenInt) = 0 := eisenBigOmega_eq_length (ps := []) (by intro h0; have := congrArg EisenInt.re h0; norm_num at this) ⟨fun _ h => by simp at h, 1, by simp [eisenNormSq], by simp⟩
      rw [h1eq] at hsq_eq ⊢; exact ⟨hsq_eq, by rw [hsq_eq, hbg1]; norm_num [chi3Int]⟩
    · set p := n.minFac; set m := n / p; have hp := Nat.minFac_prime (by linarith); have hpm : p * m = n := Nat.mul_div_cancel' (Nat.minFac_dvd n)
      have hm1 : 1 ≤ m := Nat.div_pos (Nat.minFac_le (by linarith)) hp.pos
      have hp_nd3 : ¬ (3 ∣ m) := fun hd => hnd3 (dvd_trans hd ⟨p, by dsimp only [p, m] at *; rw [mul_comm, hpm]⟩)
      have hp3 : p % 3 = 1 ∨ p % 3 = 2 := (eq_or_lt_of_le (Nat.zero_le (p % 3))).elim (fun h0 => absurd (Nat.dvd_of_mod_eq_zero h0.symm) fun hd => hnd3 (dvd_trans hd (Nat.minFac_dvd n))) fun hlt0 => if h1 : p % 3 = 1 then Or.inl h1 else Or.inr (le_antisymm (Nat.le_of_lt_succ (Nat.mod_lt p (by norm_num))) (Nat.succ_le_of_lt (lt_of_le_of_ne (Nat.succ_le_of_lt hlt0) (Ne.symm h1))))
      have hm_c3 : (-1 : ℤ) ^ eisenBigOmega ⟨(m : ℤ), 0⟩ = chi3Int (m : ℤ) := by have h := ih m (Nat.div_lt_self (by linarith) hp.two_le) hm1 hp_nd3; exact congrArg EisenInt.re (h.1.symm.trans h.2)
      have hne : ∀ k : ℕ, 1 ≤ k → (⟨(k : ℤ), 0⟩ : EisenInt) ≠ 0 := fun k hk h0 => by have := congrArg EisenInt.re h0; change (k : ℤ) = 0 at this; linarith
      have hn_eq : (⟨(n : ℤ), 0⟩ : EisenInt) = ⟨(p : ℤ), 0⟩ * ⟨(m : ℤ), 0⟩ := by (conv_lhs => rw [← hpm]); ext <;> simp [Nat.cast_mul]
      refine ⟨hsq_eq, ?_⟩; rw [hsq_eq, hn_eq, eisenBigOmega_mul (hne p hp.pos) (hne m hm1), pow_add, eisen_prime_splitting_mod3 hp hp3, hm_c3]; (conv_rhs => rw [← hpm]); rw [Nat.cast_mul, chi3Int_mul]
private lemma chi23Int_mul (a b : ℤ) : chi23Int (a * b) = chi23Int a * chi23Int b := by
  have : Fact (Nat.Prime 23) := ⟨by norm_num⟩; have h23z : ((23 : ℕ) : ℤ) = 23 := rfl
  have hz_iff : ∀ x : ℤ, (x % 23 = 0 ↔ (x : ZMod 23) = 0) ∧ (((x % 23) ^ 11) % 23 = 1 ↔ (x : ZMod 23) ^ 11 = 1) := fun x =>
    ⟨⟨fun h => (ZMod.intCast_zmod_eq_zero_iff_dvd x 23).mpr (by simpa using Int.dvd_of_emod_eq_zero h), fun h => Int.emod_eq_zero_of_dvd (by simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd x 23).mp h)⟩,
     ⟨fun h => by rw [← ZMod.intCast_mod x 23, h23z, ← Int.cast_pow, ← ZMod.intCast_mod ((x % 23) ^ 11) 23, h23z, h]; simp,
      fun h => by obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd ((x % 23) ^ 11 - 1) 23).mp (by push_cast; rw [← h23z, ZMod.intCast_mod, h, sub_self]); rw [h23z] at hk; rw [(by linarith [hk] : (x % 23) ^ 11 = 1 + k * 23), Int.add_mul_emod_self_right]; norm_num⟩⟩
  have hc_val : ∀ x : ℤ, (x : ZMod 23) ≠ 0 → (x : ZMod 23) ^ 11 = 1 ∨ (x : ZMod 23) ^ 11 = -1 := fun x hx =>
    (mul_eq_zero.mp (by rw [show ((x : ZMod 23) ^ 11 - 1) * ((x : ZMod 23) ^ 11 + 1) = (x : ZMod 23) ^ 22 - 1 by ring, ZMod.pow_card_sub_one_eq_one hx, sub_self])).imp sub_eq_zero.mp eq_neg_of_add_eq_zero_left
  have h1_ne : (1 : ZMod 23) ≠ -1 := fun h => by obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd 2 23).mp (by norm_num; linear_combination h : ((2 : ℤ) : ZMod 23) = 0); rw [h23z] at hk; rcases le_or_gt k 0 with _ | _ <;> nlinarith [hk]
  by_cases ha0 : (a : ZMod 23) = 0; · unfold chi23Int; rw [ite_eq_left ((hz_iff a).1.mpr ha0), ite_eq_left ((hz_iff (a * b)).1.mpr (by push_cast; rw [ha0, zero_mul])), zero_mul]
  by_cases hb0 : (b : ZMod 23) = 0; · unfold chi23Int; rw [ite_eq_left ((hz_iff b).1.mpr hb0), ite_eq_left ((hz_iff (a * b)).1.mpr (by push_cast; rw [hb0, mul_zero])), mul_zero]
  unfold chi23Int; rw [ite_eq_right (mt (hz_iff _).1.mp (by push_cast; exact mul_ne_zero ha0 hb0)), ite_eq_right (mt (hz_iff _).1.mp ha0), ite_eq_right (mt (hz_iff _).1.mp hb0)]
  rcases hc_val a ha0 with ha1 | ha1 <;> rcases hc_val b hb0 with hb1 | hb1
  · rw [ite_eq_left ((hz_iff _).2.mpr (by push_cast; rw [mul_pow, ha1, hb1, mul_one])), ite_eq_left ((hz_iff a).2.mpr ha1), ite_eq_left ((hz_iff b).2.mpr hb1)]; norm_num
  · rw [ite_eq_right (mt (hz_iff _).2.mp (by push_cast; rw [mul_pow, ha1, hb1, mul_neg_one]; exact h1_ne.symm)), ite_eq_left ((hz_iff a).2.mpr ha1), ite_eq_right (mt (hz_iff b).2.mp (hb1 ▸ h1_ne.symm))]; norm_num
  · rw [ite_eq_right (mt (hz_iff _).2.mp (by push_cast; rw [mul_pow, ha1, hb1, neg_one_mul]; exact h1_ne.symm)), ite_eq_right (mt (hz_iff a).2.mp (ha1 ▸ h1_ne.symm)), ite_eq_left ((hz_iff b).2.mpr hb1)]; norm_num
  · rw [ite_eq_left ((hz_iff _).2.mpr (by push_cast; rw [mul_pow, ha1, hb1]; ring)), ite_eq_right (mt (hz_iff a).2.mp (ha1 ▸ h1_ne.symm)), ite_eq_right (mt (hz_iff b).2.mp (hb1 ▸ h1_ne.symm))]; norm_num
theorem d23IdealParityRotor_chi23_lock : ∀ (n : ℕ), 1 ≤ n → ¬ (23 ∣ n) → d23IdealParityRotor (d23Omega n) = chi23Int (n : ℤ) := by
  intro n; induction n using Nat.strong_induction_on with | ind n ih =>
    intro hn hnd23; rcases eq_or_lt_of_le hn with rfl | hn2
    · unfold d23IdealParityRotor d23Omega weightedPrimeSum; simp [primeDivisorSupport, chi23Int]
    · set p := n.minFac; set m := n / p; have hp := Nat.minFac_prime (by linarith); have hpm : p * m = n := Nat.mul_div_cancel' (Nat.minFac_dvd n)
      have hm1 : 1 ≤ m := Nat.div_pos (Nat.minFac_le (by linarith)) hp.pos; have hp_nd : ¬ (23 ∣ p) := fun hd => hnd23 (dvd_trans hd (Nat.minFac_dvd n))
      have hm_nd : ¬ (23 ∣ m) := fun hd => hnd23 (dvd_trans hd ⟨p, by dsimp only [p, m] at *; rw [mul_comm, hpm]⟩)
      have hp_par : d23IdealParityRotor (d23Omega p) = chi23Int (p : ℤ) := by
        unfold d23IdealParityRotor d23Omega weightedPrimeSum; rw [support_prime_eq_singleton hp, Finset.sum_singleton, eDepthExec_prime_self hp, mul_one]
        have hp_mod0 : (p : ℤ) % 23 ≠ 0 := fun h => hp_nd (Int.ofNat_dvd.mp (Int.dvd_of_emod_eq_zero h))
        by_cases hc : chi23Int (p : ℤ) = 1; · dsimp only; rw [ite_eq_left hc, hc]; norm_num
        · dsimp only; rw [ite_eq_right hc]; unfold chi23Int at hc ⊢; rw [ite_eq_right hp_mod0] at hc ⊢; rw [ite_eq_right (fun h => hc (ite_eq_left h))]; norm_num
      unfold d23IdealParityRotor d23Omega at *; (conv_lhs => rw [← hpm, weightedPrimeSum_mul _ hp.pos hm1, pow_add]); rw [hp_par, ih m (Nat.div_lt_self (by linarith) hp.two_le) hm1 hm_nd, ← hpm, Nat.cast_mul, chi23Int_mul]
theorem d23_principal_hnf_parity_witnesses :
    (idealMul (⟨2, 0, 1⟩ : IdealHNF 23) ⟨2, 1, 1⟩ = ⟨2, 0, 2⟩ ∧ d23IdealListParityRotor [⟨2, 0, 1⟩, ⟨2, 1, 1⟩] = chi23Int 2) ∧
    (idealMul (⟨3, 0, 1⟩ : IdealHNF 23) ⟨3, 2, 1⟩ = ⟨3, 0, 3⟩ ∧ d23IdealListParityRotor [⟨3, 0, 1⟩, ⟨3, 2, 1⟩] = chi23Int 3) ∧
    (IsValidIdealHNF 23 ⟨5, 0, 5⟩ ∧ d23IdealListParityRotor [⟨5, 0, 5⟩] = chi23Int 5) ∧
    (idealMul (idealMul (⟨2, 0, 1⟩ : IdealHNF 23) ⟨2, 1, 1⟩) ⟨5, 0, 5⟩ = ⟨10, 0, 10⟩ ∧ d23IdealListParityRotor [⟨2, 0, 1⟩, ⟨2, 1, 1⟩, ⟨5, 0, 5⟩] = chi23Int 10) := by
  have hm := d23_valid_prime_ideals_and_exact_mul; have h23 : (23 : ℕ) % 4 = 3 := by norm_num
  have h5_val : IsValidIdealHNF 23 ⟨5, 0, 5⟩ := by simp only [IsValidIdealHNF, h23, ↓reduceIte]; exact ⟨by norm_num, ⟨1, by norm_num⟩, ⟨0, by norm_num⟩, by norm_num, ⟨6, by norm_num⟩⟩
  have h10 : Nat.xgcd 10 10 = (1, 0) := by unfold Nat.xgcd; rw [Nat.xgcdAux_rec (by norm_num)]; norm_num
  have hx10 : Int.gcdA (10 : ℤ) 10 = 1 ∧ Int.gcdB (10 : ℤ) 10 = 0 := ⟨by change Nat.gcdA 10 10 = 1; simp [Nat.gcdA, h10], by change Nat.gcdB 10 10 = 0; simp [Nat.gcdB, h10]⟩
  have h25 : idealMul (⟨2, 0, 2⟩ : IdealHNF 23) ⟨5, 0, 5⟩ = ⟨10, 0, 10⟩ := by unfold idealMul bezoutCombinePair; dsimp only; norm_num; simp only [hx10.2]; norm_num
  exact ⟨⟨hm.2.1, by norm_num [d23IdealListParityRotor, chi23Int]⟩, ⟨hm.2.2.1, by norm_num [d23IdealListParityRotor, chi23Int]⟩, ⟨h5_val, by norm_num [d23IdealListParityRotor, chi23Int]⟩, ⟨by rw [hm.2.1, h25], by norm_num [d23IdealListParityRotor, chi23Int]⟩⟩
/-- **2D `V4-L01` (LPF Cofactor Inverse-Turn Law in `ℤ[i]`):** -/
theorem gaussLPF_cofactor_inverse_turn {α π cof : GaussInt} (hαQ : gaussInPrimaryQ1 α) (hlpf : IsGaussLPF π α) (hfac : α = π * cof) :
    gaussQuarterTurnRotor (gaussPrimaryPart cof) = (-gaussI) * gaussQuarterTurnRotor α := by
  have hπ_ne : π ≠ 0 := (gaussNormSq_pos_iff π).mp (by linarith [hlpf.1.2.1]); have hcof_ne : cof ≠ 0 := fun h0 => by have := hαQ.1; rw [hfac, h0, mul_zero] at this; simp at this
  have hbo : gaussBigOmega α = 1 + gaussBigOmega (gaussPrimaryPart cof) := by rw [hfac, gaussBigOmega_mul hπ_ne hcof_ne, gaussBigOmega_prime hlpf.1, gaussBigOmega_primaryPart hcof_ne]
  unfold gaussQuarterTurnRotor; rw [hbo, pow_add, pow_one, ← mul_assoc, show (-gaussI) * gaussI = 1 by ext <;> simp [gaussI], one_mul]

-- SECTION 4: `PseudoSpecies9` ALIGNMENT & RING FLATTENING (`Ψ_G` & `Ψ_E`)
theorem presenceCoarse9Of_pureCube_unified (I : IndexedRSC5Tuple) (hk : I.k = 0) (hj : I.j = 0) (hell : 1 ≤ I.ell) : presenceCoarse9Of I = .PS_C := by
  unfold presenceCoarse9Of; have hl0 : (I.ell == 0) = false := beq_eq_false_iff_ne.mpr (by linarith); simp [hk, hj, hl0]
def gaussFlatten (α : GaussInt) : GaussInt := gaussQuarterTurnRotor α * α
def eisenFlatten (α : EisenInt) : EisenInt := eisenSixthTurnRotor α * α
def gaussPrimeExR (fs : List (GaussInt × ℕ)) : GaussInt := (fs.map (fun pe => pe.1 ^ linExp pe.2)).prod
def gaussPrimeExS (fs : List (GaussInt × ℕ)) : GaussInt := (fs.map (fun pe => pe.1 ^ sqExp pe.2)).prod
def gaussPrimeExC (fs : List (GaussInt × ℕ)) : GaussInt := (fs.map (fun pe => pe.1 ^ cbExp pe.2)).prod
private lemma gaussPrimeEx_reconstruct (fs : List (GaussInt × ℕ)) : gaussPrimeExR fs * (gaussPrimeExS fs) ^ 2 * (gaussPrimeExC fs) ^ 3 = gaussSigProd fs := by
  induction fs with | nil => simp [gaussPrimeExR, gaussPrimeExS, gaussPrimeExC, gaussSigProd] | cons pe rest ih =>
    have hrec := (local_primeEx_reconstruct_and_exclusivity pe.2).1; unfold gaussPrimeExR gaussPrimeExS gaussPrimeExC gaussSigProd at ih ⊢; simp only [List.map_cons, List.prod_cons] at ih ⊢
    rw [show (pe.1 ^ linExp pe.2 * (rest.map (fun x => x.1 ^ linExp x.2)).prod) * (pe.1 ^ sqExp pe.2 * (rest.map (fun x => x.1 ^ sqExp x.2)).prod) ^ 2 * (pe.1 ^ cbExp pe.2 * (rest.map (fun x => x.1 ^ cbExp x.2)).prod) ^ 3 = (pe.1 ^ linExp pe.2 * (pe.1 ^ sqExp pe.2) ^ 2 * (pe.1 ^ cbExp pe.2) ^ 3) * ((rest.map (fun x => x.1 ^ linExp x.2)).prod * (rest.map (fun x => x.1 ^ sqExp x.2)).prod ^ 2 * (rest.map (fun x => x.1 ^ cbExp x.2)).prod ^ 3) by ring, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add, mul_comm (sqExp pe.2) 2, mul_comm (cbExp pe.2) 3, hrec, ih]
theorem gaussFlatten_triadic_rsc_eq {α : GaussInt} (hα : gaussInPrimaryQ1 α) :
    let fs := gaussFactorList α; let I := gaussIndexedRSC5Of fs
    ∃ u_rsc : GaussInt, gaussNormSq u_rsc = 1 ∧ α = u_rsc * gaussSigProd fs ∧ gaussQuarterTurnRotor α = triadicIndexedRotor I.k I.B I.ell ∧
      (gaussI ^ I.k * gaussPrimeExR fs) * (gaussI ^ I.B * gaussPrimeExS fs) ^ 2 * (gaussI ^ I.ell * gaussPrimeExC fs) ^ 3 * u_rsc = gaussFlatten α := by
  dsimp only; obtain ⟨_, _, u_rsc, hu_rsc, hα_eq⟩ := gaussFactorList_spec (α := α) (fun h0 => by have := hα.1; rw [h0] at this; exact absurd this (by norm_num [gauss_zero_re]))
  set fs := gaussFactorList α; set I := gaussIndexedRSC5Of fs
  have hcons : I.k + 2 * I.B + 3 * I.ell = gaussBigOmega α := by
    have hsum : ∀ l : List (GaussInt × ℕ), (l.map (fun pe => linExp pe.2)).sum + 2 * (l.map (fun pe => sqExp pe.2)).sum + 3 * (l.map (fun pe => cbExp pe.2)).sum = gaussBigOmegaOf l := fun l => by
      induction l with | nil => simp [gaussBigOmegaOf] | cons pe rest ih => have := (local_primeEx_reconstruct_and_exclusivity pe.2).1; unfold gaussBigOmegaOf at ih ⊢; simp only [List.map_cons, List.sum_cons] at ih ⊢; linarith
    exact hsum fs
  have hsq : gaussI ^ 2 = (-1 : GaussInt) := by rw [pow_two]; exact gaussI_sq
  have hcb : gaussI ^ 3 = -gaussI := by rw [show (3 : ℕ) = 2 + 1 by rfl, pow_add, hsq, pow_one]; ring
  have hrot : gaussQuarterTurnRotor α = triadicIndexedRotor I.k I.B I.ell := by unfold gaussQuarterTurnRotor triadicIndexedRotor; rw [← hcons, pow_add, pow_add, pow_mul, pow_mul, hsq, hcb]
  have htri_pow : gaussI ^ I.k * (gaussI ^ I.B) ^ 2 * (gaussI ^ I.ell) ^ 3 = triadicIndexedRotor I.k I.B I.ell := by
    unfold triadicIndexedRotor; rw [← pow_mul gaussI I.B 2, mul_comm I.B 2, pow_mul gaussI 2 I.B, hsq, ← pow_mul gaussI I.ell 3, mul_comm I.ell 3, pow_mul gaussI 3 I.ell, hcb]
  exact ⟨u_rsc, hu_rsc, hα_eq, hrot, by rw [show (gaussI ^ I.k * gaussPrimeExR fs) * (gaussI ^ I.B * gaussPrimeExS fs) ^ 2 * (gaussI ^ I.ell * gaussPrimeExC fs) ^ 3 * u_rsc = (gaussI ^ I.k * (gaussI ^ I.B) ^ 2 * (gaussI ^ I.ell) ^ 3) * (u_rsc * (gaussPrimeExR fs * (gaussPrimeExS fs) ^ 2 * (gaussPrimeExC fs) ^ 3)) by ring, htri_pow, gaussPrimeEx_reconstruct, ← hα_eq, ← hrot]; rfl⟩
private lemma gaussPrimaryDecompose_unit_mul {u α : GaussInt} (hu : gaussNormSq u = 1) (hα : gaussInPrimaryQ1 α) :
    gaussPrimaryUnit (u * α) = u ∧ gaussPrimaryPart (u * α) = α := by
  have hun : gaussPrimaryUnit (u * α) = u := by
    rcases (gaussNormSq_eq_one_iff u).mp hu with rfl | rfl | rfl | rfl <;> unfold gaussPrimaryUnit
    · simp only [one_mul]; exact ite_eq_left ⟨hα.1, hα.2⟩
    · simp only [neg_one_mul, gauss_neg_re, gauss_neg_im]; rw [ite_eq_right (fun h => by linarith [hα.1, h.1]), ite_eq_right (fun h => by linarith [hα.2, h.2]), ite_eq_left ⟨by linarith [hα.1], by linarith [hα.2]⟩]
    · simp only [gauss_mul_re, gauss_mul_im, gaussI, zero_mul, one_mul, zero_sub, zero_add]; rw [ite_eq_right (fun h => by linarith [hα.2, h.1]), ite_eq_left ⟨by linarith [hα.2], hα.1⟩]
    · simp only [neg_mul, gauss_neg_re, gauss_neg_im, gauss_mul_re, gauss_mul_im, gaussI, zero_mul, one_mul, zero_sub, neg_neg, zero_add]; rw [ite_eq_right (fun h => by linarith [hα.1, h.2]), ite_eq_right (fun h => by linarith [hα.1, h.2]), ite_eq_right (fun h => by linarith [hα.2, h.2])]
  have hmc : gaussConj u * u = 1 := by rcases (gaussNormSq_eq_one_iff u).mp hu with rfl | rfl | rfl | rfl <;> ext <;> simp [gaussConj, gaussI]
  exact ⟨hun, by unfold gaussPrimaryPart; rw [hun, ← mul_assoc, hmc, one_mul]⟩
theorem gaussFlatten_lossless_and_injective_on_Q1 :
    (∀ α, gaussInPrimaryQ1 α → gaussPrimaryUnit (gaussFlatten α) = gaussQuarterTurnRotor α ∧ gaussPrimaryPart (gaussFlatten α) = α) ∧
    (∀ α₁ α₂, gaussInPrimaryQ1 α₁ → gaussInPrimaryQ1 α₂ → gaussFlatten α₁ = gaussFlatten α₂ → α₁ = α₂) :=
  let hdec : ∀ α, gaussInPrimaryQ1 α → gaussPrimaryUnit (gaussFlatten α) = gaussQuarterTurnRotor α ∧ gaussPrimaryPart (gaussFlatten α) = α := fun α hα => gaussPrimaryDecompose_unit_mul (omegaQuarterTurnRotor_normSq_eq_one (gaussBigOmega α)) hα
  ⟨hdec, fun α₁ α₂ h₁ h₂ heq => by rw [← (hdec α₁ h₁).2, heq, (hdec α₂ h₂).2]⟩
private lemma eisenZeta6_pow_normSq_one (m : ℕ) : eisenNormSq (eisenZeta6 ^ m) = 1 := by induction m with | zero => simp [eisenNormSq] | succ k ih => rw [pow_succ, eisenNormSq_mul, ih]; simp [eisenNormSq, eisenZeta6]
theorem eisenFlatten_lossless_and_injective_on_S6 :
    (∀ α, eisenInPrimaryS6 α → eisenPrimaryUnit (eisenFlatten α) = eisenSixthTurnRotor α ∧ eisenPrimaryPart (eisenFlatten α) = α) ∧
    (∀ α₁ α₂, eisenInPrimaryS6 α₁ → eisenInPrimaryS6 α₂ → eisenFlatten α₁ = eisenFlatten α₂ → α₁ = α₂) := by
  have hdec : ∀ α, eisenInPrimaryS6 α → eisenPrimaryUnit (eisenFlatten α) = eisenSixthTurnRotor α ∧ eisenPrimaryPart (eisenFlatten α) = α := fun α hα => by
    set u := eisenSixthTurnRotor α; have hu := eisenZeta6_pow_normSq_one (eisenBigOmega α)
    have hun : eisenPrimaryUnit (u * α) = u := by
      rcases (eisenNormSq_eq_one_iff u).mp hu with hu1 | hu1 | hu1 | hu1 | hu1 | hu1 <;> rw [hu1] <;> unfold eisenPrimaryUnit
      · simp only [one_mul]; exact ite_eq_left ⟨hα.2, hα.1⟩
      · simp only [eisen_mul_re, eisen_mul_om, eisenZeta6, one_mul]; rw [ite_eq_right (fun h => by linarith [hα.1, hα.2, h.1, h.2]), ite_eq_left ⟨by linarith [hα.1], by linarith [hα.2]⟩]
      · simp only [eisen_mul_re, eisen_mul_om, zero_mul, one_mul, zero_sub, zero_add]; rw [ite_eq_right (fun h => by linarith [hα.1, hα.2, h.1, h.2]), ite_eq_right (fun h => by linarith [hα.1, hα.2, h.1, h.2]), ite_eq_left ⟨by linarith [hα.2], by linarith [hα.1]⟩]
      · simp only [neg_one_mul, eisen_neg_re, eisen_neg_om]; rw [ite_eq_right (fun h => by linarith [hα.1, hα.2, h.1, h.2]), ite_eq_right (fun h => by linarith [hα.1, hα.2, h.1, h.2]), ite_eq_right (fun h => by linarith [hα.1, hα.2, h.1, h.2]), ite_eq_left ⟨by linarith [hα.1], by linarith [hα.2]⟩]
      · simp only [eisen_mul_re, eisen_mul_om, neg_mul, one_mul, sub_neg_eq_add]; rw [ite_eq_right (fun h => by linarith [hα.1, hα.2, h.1, h.2]), ite_eq_right (fun h => by linarith [hα.1, hα.2, h.1, h.2]), ite_eq_right (fun h => by linarith [hα.1, hα.2, h.1, h.2]), ite_eq_right (fun h => by linarith [hα.1, hα.2, h.1, h.2]), ite_eq_left ⟨by linarith [hα.1], by linarith [hα.2]⟩]
      · simp only [eisen_mul_re, eisen_mul_om, zero_mul, zero_sub, neg_mul, one_mul, neg_neg, zero_add]; rw [ite_eq_right (fun h => by linarith [hα.1, hα.2, h.1, h.2]), ite_eq_right (fun h => by linarith [hα.1, hα.2, h.1, h.2]), ite_eq_right (fun h => by linarith [hα.1, hα.2, h.1, h.2]), ite_eq_right (fun h => by linarith [hα.1, hα.2, h.1, h.2]), ite_eq_right (fun h => by linarith [hα.1, hα.2, h.1, h.2])]
    have hmc : eisenConj u * u = 1 := by rcases (eisenNormSq_eq_one_iff u).mp hu with hu1 | hu1 | hu1 | hu1 | hu1 | hu1 <;> rw [hu1] <;> ext <;> simp [eisenConj, eisenZeta6]
    exact ⟨hun, by unfold eisenPrimaryPart eisenFlatten; rw [hun, ← mul_assoc, hmc, one_mul]⟩
  exact ⟨hdec, fun α₁ α₂ h₁ h₂ heq => by rw [← (hdec α₁ h₁).2, heq, (hdec α₂ h₂).2]⟩
theorem gaussPrimaryPrime_iff_bigOmega_eq_one (α : GaussInt) : isGaussPrimaryPrime α ↔ gaussInPrimaryQ1 α ∧ 2 ≤ gaussNormSq α ∧ gaussBigOmega α = 1 := by
  refine ⟨fun h => ⟨h.1, h.2.1, gaussBigOmega_prime h⟩, fun ⟨hQ, h2, hbo⟩ => ?_⟩; obtain ⟨_, hs, u, hu, hα_eq⟩ := gaussFactorList_spec ((gaussNormSq_pos_iff α).mp (by linarith))
  cases hfl : gaussFactorList α with
  | nil => unfold gaussBigOmega at hbo; rw [hfl] at hbo; simp [gaussBigOmegaOf] at hbo
  | cons pe rest =>
    have hpe := hs pe (hfl ▸ List.mem_cons_self); have hsum : pe.2 + (rest.map Prod.snd).sum = 1 := by unfold gaussBigOmega gaussBigOmegaOf at hbo; rw [hfl] at hbo; simpa using hbo
    have hpe2 : pe.2 = 1 := by linarith [hpe.2, Nat.zero_le (rest.map Prod.snd).sum]
    have hrest : rest = [] := by cases rest with | nil => rfl | cons q t => have hq := hs q (hfl ▸ List.mem_cons_of_mem _ List.mem_cons_self); simp only [List.map_cons, List.sum_cons] at hsum; linarith [hq.2, Nat.zero_le (List.map Prod.snd t).sum]
    subst hrest; have hα_u : α = u * pe.1 := by rw [hα_eq, hfl]; simp [gaussSigProd, hpe2]
    have hu1 : u = 1 := (gaussPrimaryDecompose_unit_mul hu hpe.1.1).1.symm.trans (by rw [← hα_u]; unfold gaussPrimaryUnit; exact ite_eq_left ⟨hQ.1, hQ.2⟩)
    rw [hu1, one_mul] at hα_u; exact hα_u ▸ hpe.1
theorem gaussFlatten_Q1_mul_and_voronoi_transport {A α β : GaussInt} (hA : A ≠ 0) (hα : gaussInPrimaryQ1 α) (hβ : gaussInPrimaryQ1 β) :
    gaussFlatten (gaussPrimaryPart (α * β)) * gaussPrimaryUnit (α * β) = gaussFlatten α * gaussFlatten β ∧
    (let z := gaussFlatten α; let c := toGaussGridCoord A z; let u_r := if c.r_slot = 0 then (1 : GaussInt) else gaussPrimaryUnit c.r_slot
     let rem := if c.r_slot = 0 then (0 : GaussInt) else gaussPrimaryPart c.r_slot
     A * c.t_wave + u_r * rem = z ∧ 2 * gaussNormSq rem ≤ gaussNormSq A ∧ gaussPrimaryUnit (ofGaussGridCoord c) = gaussQuarterTurnRotor α ∧ gaussPrimaryPart (ofGaussGridCoord c) = α) := by
  have hα_ne : α ≠ 0 := fun h0 => by have := hα.1; rw [h0] at this; simp at this
  have hβ_ne : β ≠ 0 := fun h0 => by have := hβ.1; rw [h0] at this; simp at this
  have hdec_ab := gaussPrimaryDecompose (mul_ne_zero hα_ne hβ_ne); have hadd := gaussBigOmega_Q1_mul_additive hα hβ; refine ⟨?_, ?_⟩
  · unfold gaussFlatten; rw [hadd.2, show gaussQuarterTurnRotor α * gaussQuarterTurnRotor β * gaussPrimaryPart (α * β) * gaussPrimaryUnit (α * β) = (gaussQuarterTurnRotor α * gaussQuarterTurnRotor β) * (gaussPrimaryUnit (α * β) * gaussPrimaryPart (α * β)) by ring, hdec_ab.2.2]; ring
  · dsimp only; set z := gaussFlatten α; set c := toGaussGridCoord A z; have hrec := ofGaussGridCoord_toGaussGridCoord hA z; change A * c.t_wave + c.r_slot = z at hrec
    have hbd : 2 * gaussNormSq c.r_slot ≤ gaussNormSq A := by rcases c.h_valid with ⟨h0, _⟩ | ⟨_, hb⟩; exact absurd h0 hA; exact hb
    have hdec_z := gaussFlatten_lossless_and_injective_on_Q1.1 α hα; by_cases hr0 : c.r_slot = 0
    · simp only [hr0, ↓reduceIte, mul_zero, add_zero] at hrec ⊢; dsimp only [c, z]; exact ⟨hrec, by rw [show gaussNormSq (0 : GaussInt) = 0 by simp [gaussNormSq], mul_zero]; exact gaussNormSq_nonneg A, by rw [ofGaussGridCoord_toGaussGridCoord hA z, hdec_z.1], by rw [ofGaussGridCoord_toGaussGridCoord hA z, hdec_z.2]⟩
    · simp only [hr0, ↓reduceIte]; have hdec_r := gaussPrimaryDecompose hr0; have hns_r : gaussNormSq (gaussPrimaryPart c.r_slot) = gaussNormSq c.r_slot := by have h := congrArg gaussNormSq hdec_r.2.2; rw [gaussNormSq_mul, hdec_r.1, one_mul] at h; exact h
      dsimp only [c, z]; exact ⟨by rw [hdec_r.2.2, hrec], by rw [hns_r]; exact hbd, by rw [ofGaussGridCoord_toGaussGridCoord hA z, hdec_z.1], by rw [ofGaussGridCoord_toGaussGridCoord hA z, hdec_z.2]⟩

-- SECTION 5: GENERATOR-NATIVE COUNTERCASES (`IO-GUARD-1`..`IO-GUARD-5`)
private lemma gaussPrime3_helper : isGaussPrimaryPrime ⟨3, 0⟩ := by
  rw [gaussPrime_iff_squareCutoff ⟨by norm_num, by norm_num⟩ (by unfold gaussNormSq; norm_num)]; intro δ _ hδ2 hsq hdvd
  obtain ⟨k, hk⟩ := hdvd
  have hmul := congrArg gaussNormSq hk; rw [gaussNormSq_mul] at hmul; have h9 : gaussNormSq δ ∣ 9 := ⟨gaussNormSq k, by simpa [gaussNormSq] using hmul⟩
  have hδ_eq : gaussNormSq δ = 3 := by
    have hle : gaussNormSq δ ≤ 3 := by unfold gaussNormSq at hsq ⊢; nlinarith
    rcases eq_or_lt_of_le hδ2 with h2 | _; · exfalso; rw [← h2] at h9; rcases h9 with ⟨k, hk⟩; rcases le_or_gt k 4 with _ | _ <;> linarith
    · linarith
  exact rational_to_imaginary_omega2_and_inert_witnesses.2.2.2 3 rfl δ.re δ.im hδ_eq
private lemma gaussBigOmega_pow {α : GaussInt} (hα : α ≠ 0) : ∀ k : ℕ, gaussBigOmega (α ^ k) = k * gaussBigOmega α
  | 0 => by simp [gaussBigOmega_unit (by simp [gaussNormSq] : gaussNormSq (1 : GaussInt) = 1)]
  | k + 1 => by rw [pow_succ, gaussBigOmega_mul (pow_ne_zero k hα) hα, gaussBigOmega_pow hα k, Nat.succ_mul]
theorem io_guard_1_q1_carry_drift :
    (∀ α β, gaussInPrimaryQ1 α → gaussInPrimaryQ1 β → (gaussPrimaryUnit (α * β) = gaussI ↔ α.re * β.re ≤ α.im * β.im) ∧ (gaussPrimaryUnit (α * β) = 1 ↔ α.im * β.im < α.re * β.re)) ∧
    gaussPrimaryUnit (⟨2, 1⟩ * ⟨1, 2⟩) = gaussI ∧ gaussFlatten ⟨2, 1⟩ * gaussFlatten ⟨1, 2⟩ = ⟨0, -5⟩ ∧ gaussFlatten (gaussPrimaryPart (⟨2, 1⟩ * ⟨1, 2⟩)) = ⟨-5, 0⟩ := by
  have hp21 := ig_lpf_guard1_norm5_conjugate_tie_breaking.2.2.2.1; have hp12 := ig_lpf_guard1_norm5_conjugate_tie_breaking.2.2.1
  have hu : gaussPrimaryUnit (⟨2, 1⟩ * ⟨1, 2⟩) = gaussI := ((gaussPrimaryUnit_mul_Q1_iff hp21.1 hp12.1).1).mpr (by norm_num)
  have hp5 : gaussPrimaryPart (⟨2, 1⟩ * ⟨1, 2⟩) = ⟨5, 0⟩ := by unfold gaussPrimaryPart; rw [hu]; ext <;> simp [gaussConj, gaussI]
  have hne12 : (⟨1, 2⟩ : GaussInt) ≠ 0 := fun h0 => by have := congrArg GaussInt.re h0; norm_num at this
  have hne21 : (⟨2, 1⟩ : GaussInt) ≠ 0 := fun h0 => by have := congrArg GaussInt.re h0; norm_num at this
  have hbo5 : gaussBigOmega ⟨5, 0⟩ = 2 := by rw [ig_lpf_guard1_norm5_conjugate_tie_breaking.2.2.2.2.2.2.2.1, mul_assoc, gaussBigOmega_unit_mul (by simp [gaussNormSq, gaussI]) (mul_ne_zero hne12 hne21), gaussBigOmega_mul hne12 hne21, gaussBigOmega_prime hp12, gaussBigOmega_prime hp21]
  exact ⟨fun α β hα hβ => gaussPrimaryUnit_mul_Q1_iff hα hβ, hu, by unfold gaussFlatten gaussQuarterTurnRotor; rw [gaussBigOmega_prime hp21, gaussBigOmega_prime hp12]; ext <;> simp [gaussI], by rw [hp5]; unfold gaussFlatten gaussQuarterTurnRotor; rw [hbo5]; ext <;> simp [gaussI, pow_two]⟩
theorem io_guard_2_co_occupancy_and_omega5_witness :
    let fs15 : List (GaussInt × ℕ) := [(⟨1, 1⟩, 1), (⟨1, 2⟩, 1), (⟨2, 1⟩, 1), (⟨3, 0⟩, 1), (⟨3, 2⟩, 1)]
    gaussNormSq ⟨5, 0⟩ = gaussNormSq ⟨3, 4⟩ ∧ gaussFlatten ⟨5, 0⟩ = ⟨-5, 0⟩ ∧ gaussFlatten ⟨3, 4⟩ = ⟨-3, -4⟩ ∧
    gaussFlatten ⟨1, 1⟩ = ⟨-1, 1⟩ ∧ gaussFlatten ⟨4, 4⟩ = ⟨-4, 4⟩ ∧ gaussExactSpeciesOf [(⟨1, 1⟩, 5)] = .SQ_A_C_A ∧
    gaussInPrimaryQ1 ⟨15, 75⟩ ∧ IsGaussPrimaryFactorization ⟨15, 75⟩ fs15 ∧ (∀ pe ∈ fs15, pe.2 = 1) ∧
    gaussBigOmega ⟨15, 75⟩ = 5 ∧ gaussQuarterTurnRotor ⟨15, 75⟩ = gaussI ∧ ¬ isGaussPrimaryPrime ⟨15, 75⟩ := by
  dsimp only; have hp11 : isGaussPrimaryPrime ⟨1, 1⟩ := ringPrime_of_normSq_prime gaussNormSq gaussInPrimaryQ1 isGaussPrimaryPrime gaussNormSq_mul gaussNormSq_nonneg gaussPrime_iff_squareCutoff (π := ⟨1, 1⟩) ⟨by norm_num, by norm_num⟩ (p := 2) (by norm_num) (by unfold gaussNormSq; norm_num); have hp12 := ig_lpf_guard1_norm5_conjugate_tie_breaking.2.2.1; have hp21 := ig_lpf_guard1_norm5_conjugate_tie_breaking.2.2.2.1; have hp3 := gaussPrime3_helper
  have hp13 : isGaussPrimaryPrime ⟨3, 2⟩ := ringPrime_of_normSq_prime gaussNormSq gaussInPrimaryQ1 isGaussPrimaryPrime gaussNormSq_mul gaussNormSq_nonneg gaussPrime_iff_squareCutoff (π := ⟨3, 2⟩) ⟨by norm_num, by norm_num⟩ (p := 13) (by norm_num) (by unfold gaussNormSq; norm_num); have hne11 : (⟨1, 1⟩ : GaussInt) ≠ 0 := (fun h0 => (by have := congrArg GaussInt.re h0; norm_num at this)); have hne12 : (⟨1, 2⟩ : GaussInt) ≠ 0 := (fun h0 => (by have := congrArg GaussInt.re h0; norm_num at this)); have hne21 : (⟨2, 1⟩ : GaussInt) ≠ 0 := (fun h0 => (by have := congrArg GaussInt.re h0; norm_num at this))
  have hbo5 : gaussBigOmega ⟨5, 0⟩ = 2 := by rw [ig_lpf_guard1_norm5_conjugate_tie_breaking.2.2.2.2.2.2.2.1, mul_assoc, gaussBigOmega_unit_mul (by simp [gaussNormSq, gaussI]) (mul_ne_zero hne12 hne21), gaussBigOmega_mul hne12 hne21, gaussBigOmega_prime hp12, gaussBigOmega_prime hp21]
  have hbo34 : gaussBigOmega ⟨3, 4⟩ = 2 := by rw [show (⟨3, 4⟩ : GaussInt) = ⟨2, 1⟩ * ⟨2, 1⟩ by ext <;> norm_num, gaussBigOmega_mul hne21 hne21, gaussBigOmega_prime hp21]
  have hbo44 : gaussBigOmega ⟨4, 4⟩ = 5 := by rw [show (⟨4, 4⟩ : GaussInt) = (-1 : GaussInt) * ⟨1, 1⟩ ^ 5 by ext <;> simp [pow_succ], gaussBigOmega_unit_mul (by simp [gaussNormSq]) (pow_ne_zero 5 hne11), gaussBigOmega_pow hne11 5, gaussBigOmega_prime hp11]
  have hpw15 : ([(⟨1, 1⟩, 1), (⟨1, 2⟩, 1), (⟨2, 1⟩, 1), (⟨3, 0⟩, 1), (⟨3, 2⟩, 1)] : List (GaussInt × ℕ)).Pairwise (fun a b => gaussLexLT a.1 b.1) := by
    refine List.pairwise_cons.mpr ⟨fun pe h => ?_, List.pairwise_cons.mpr ⟨fun pe h => ?_, List.pairwise_cons.mpr ⟨fun pe h => ?_, List.pairwise_cons.mpr ⟨fun pe h => ?_, List.pairwise_cons.mpr ⟨fun _ h => by simp at h, List.Pairwise.nil⟩⟩⟩⟩⟩ <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    · rcases h with rfl | rfl | rfl | rfl <;> exact Or.inl (by norm_num [gaussNormSq])
    · rcases h with rfl | rfl | rfl; exact Or.inr ⟨by norm_num [gaussNormSq], Or.inl (by norm_num)⟩; exact Or.inl (by norm_num [gaussNormSq]); exact Or.inl (by norm_num [gaussNormSq])
    · rcases h with rfl | rfl <;> exact Or.inl (by norm_num [gaussNormSq])
    · subst h; exact Or.inl (by norm_num [gaussNormSq])
  have hfac15 : IsGaussPrimaryFactorization ⟨15, 75⟩ [(⟨1, 1⟩, 1), (⟨1, 2⟩, 1), (⟨2, 1⟩, 1), (⟨3, 0⟩, 1), (⟨3, 2⟩, 1)] := ⟨hpw15, fun pe h => by simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> first | exact ⟨hp11, le_rfl⟩ | exact ⟨hp12, le_rfl⟩ | exact ⟨hp21, le_rfl⟩ | exact ⟨hp3, le_rfl⟩ | exact ⟨hp13, le_rfl⟩, -gaussI, by simp [gaussNormSq, gaussI], by unfold gaussSigProd; ext <;> simp [gaussI]⟩
  have hbo15 : gaussBigOmega ⟨15, 75⟩ = 5 := by unfold gaussBigOmega; rw [gaussFactorList_eq_of_fac hfac15]; simp [gaussBigOmegaOf]
  have hrot15 : gaussQuarterTurnRotor ⟨15, 75⟩ = gaussI := by unfold gaussQuarterTurnRotor; rw [hbo15, show (5 : ℕ) = 4 + 1 by rfl, pow_add, gaussI_pow_four, one_mul, pow_one]
  refine ⟨by norm_num [gaussNormSq], by unfold gaussFlatten gaussQuarterTurnRotor; rw [hbo5]; ext <;> simp [gaussI, pow_two], by unfold gaussFlatten gaussQuarterTurnRotor; rw [hbo34]; ext <;> simp [gaussI, pow_two], by unfold gaussFlatten gaussQuarterTurnRotor; rw [gaussBigOmega_prime hp11]; ext <;> simp [gaussI], by unfold gaussFlatten gaussQuarterTurnRotor; rw [hbo44, show (5 : ℕ) = 4 + 1 by rfl, pow_add, gaussI_pow_four, one_mul, pow_one]; ext <;> simp [gaussI], rfl, ⟨by norm_num, by norm_num⟩, hfac15, fun pe h => by simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> rfl, hbo15, hrot15, fun hpr => by have := (gaussPrimaryPrime_iff_bigOmega_eq_one ⟨15, 75⟩).mp hpr; linarith⟩
theorem io_guard_3_unit_order_locks :
    (¬ ∃ z : EisenInt, z * z = -1) ∧ (¬ ∃ z : GaussInt, z * z = z - 1) ∧ (∀ a b : ℤ, a * a + a * b + 6 * (b * b) = 1 → b = 0 ∧ (a = 1 ∨ a = -1)) ∧
    idealMul (idealMul (⟨2, 0, 1⟩ : IdealHNF 23) ⟨2, 0, 1⟩) ⟨2, 0, 1⟩ = ⟨8, 6, 1⟩ := by
  have hsq_nn : ∀ x : ℤ, 0 ≤ x * x := fun x => (Int.le_total x 0).elim (fun hx => Int.neg_mul_neg x x ▸ Int.mul_nonneg (Int.neg_nonneg_of_nonpos hx) (Int.neg_nonneg_of_nonpos hx)) (fun hx => Int.mul_nonneg hx hx); have hz2 : (0 : ℤ) ≤ 2 := Int.natCast_nonneg 2; have hz1 : (0 : ℤ) ≤ 1 := Int.natCast_nonneg 1; have hsq4 : ∀ x : ℤ, 2 ≤ x → 4 ≤ x * x := fun x hx => Int.mul_le_mul hx hx hz2 (Int.le_trans hz2 hx)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨z, hz⟩; have hmul : eisenNormSq z * eisenNormSq z = 1 := by rw [← eisenNormSq_mul, hz]; rfl
    have hz1_eq : eisenNormSq z = 1 := (Int.lt_or_eq_of_le (eisenNormSq_nonneg z)).elim (fun hzpos => (Int.lt_or_eq_of_le (show (1 : ℤ) ≤ eisenNormSq z from by have h := Int.add_one_le_of_lt hzpos; rwa [show (0 : ℤ) + 1 = 1 by rfl] at h)).elim (fun hzgt => False.elim (by have hc := hsq4 (eisenNormSq z) (by have h := Int.add_one_le_of_lt hzgt; rwa [show (1 : ℤ) + 1 = 2 by rfl] at h); rw [hmul] at hc; cases hc)) fun hz1e => hz1e.symm) fun hz0 => False.elim (by rw [← hz0] at hmul; cases hmul)
    have hr := congrArg EisenInt.re hz; have ho := congrArg EisenInt.om hz; rcases (eisenNormSq_eq_one_iff z).mp hz1_eq with rfl | rfl | rfl | rfl | rfl | rfl <;> [cases hr; cases hr; cases ho; cases hr; cases ho; cases ho]
  · rintro ⟨z, hz⟩; have hre := congrArg GaussInt.re hz; have him := congrArg GaussInt.im hz; simp only [gauss_mul_re, gauss_mul_im, gauss_sub_re, gauss_sub_im, gauss_one_re, gauss_one_im] at hre him
    exact match decEq z.im 0 with | isTrue hi0 => (by rw [hi0, Int.mul_zero, Int.sub_zero] at hre; have hsq := hsq_nn (2 * z.re - 1); rw [show (2 * z.re - 1) * (2 * z.re - 1) = 4 * (z.re * z.re - (z.re - 1)) - 3 by ring, hre, show 4 * (z.re - 1 - (z.re - 1)) - 3 = -3 by ring] at hsq; cases hsq) | isFalse hi0 => (by have h2r : 2 * z.re - 1 = 0 := (Int.mul_eq_zero.mp (by rw [show (2 * z.re - 1) * z.im = (z.re * z.im + z.im * z.re) - z.im by ring, him, show z.im - 0 - z.im = 0 by ring])).resolve_right hi0; exact (Int.le_total z.re 0).elim (fun h => by have hle := Int.add_le_add_right (Int.mul_le_mul_of_nonneg_left h hz2) (-1); rw [show 2 * z.re + -1 = 2 * z.re - 1 by ring, h2r, Int.mul_zero] at hle; cases hle) fun h => (Int.lt_or_eq_of_le h).elim (fun hgt => by have hle := Int.add_le_add_right (Int.mul_le_mul_of_nonneg_left (show (1 : ℤ) ≤ z.re from by have ha := Int.add_one_le_of_lt hgt; rwa [show (0 : ℤ) + 1 = 1 by rfl] at ha) hz2) (-1); rw [show 2 * z.re + -1 = 2 * z.re - 1 by ring, h2r] at hle; cases hle) fun heq => by rw [← heq] at h2r; cases h2r)
  · intro a b h; have h4 : (2 * a + b) * (2 * a + b) + 23 * (b * b) = 4 := by rw [show (2 * a + b) * (2 * a + b) + 23 * (b * b) = 4 * (a * a + a * b + 6 * (b * b)) by ring, h]; rfl
    have hb0 : b = 0 := match decEq b 0 with | isTrue hb => hb | isFalse hb => False.elim (by have hbb : 1 ≤ b * b := (Int.le_total b 0).elim (fun hbl => (Int.lt_or_eq_of_le hbl).elim (fun hblt => (by have hb1 : 1 ≤ -b := (by have ha := Int.add_le_add_right (Int.neg_le_neg (Int.add_one_le_of_lt hblt)) 1; rwa [show -(0 : ℤ) + 1 = 1 by rfl, show -(b + 1) + 1 = -b by ring] at ha); exact Int.neg_mul_neg b b ▸ Int.mul_le_mul hb1 hb1 hz1 (Int.le_trans hz1 hb1))) fun hbeq => False.elim (hb hbeq)) fun hbg => (Int.lt_or_eq_of_le hbg).elim (fun hbgt => (by have hb1 : 1 ≤ b := (by have ha := Int.add_one_le_of_lt hbgt; rwa [show (0 : ℤ) + 1 = 1 by rfl] at ha); exact Int.mul_le_mul hb1 hb1 hz1 (Int.le_trans hz1 hb1))) fun hbeq => False.elim (hb hbeq.symm); have h23 : 23 ≤ (2 * a + b) * (2 * a + b) + 23 * (b * b) := (by have ha := Int.add_le_add (hsq_nn (2 * a + b)) (Int.mul_le_mul_of_nonneg_left hbb (Int.natCast_nonneg 23)); rwa [Int.zero_add, Int.mul_one] at ha); rw [h4] at h23; cases h23)
    rw [hb0, show a * a + a * 0 + 6 * (0 * 0) = a * a by ring] at h; refine ⟨hb0, (Int.le_total a (-2)).elim (fun ha2 => False.elim (by have hc := Int.neg_mul_neg a a ▸ hsq4 (-a) (by have hn := Int.neg_le_neg ha2; rwa [show -(-2 : ℤ) = 2 by rfl] at hn); rw [h] at hc; cases hc)) fun hna2 => (Int.lt_or_eq_of_le hna2).elim (fun hgt2 => (Int.lt_or_eq_of_le (show (-1 : ℤ) ≤ a from by have ha := Int.add_one_le_of_lt hgt2; rwa [show (-2 : ℤ) + 1 = -1 by rfl] at ha)).elim (fun hgt1 => (Int.lt_or_eq_of_le (show (0 : ℤ) ≤ a from by have ha := Int.add_one_le_of_lt hgt1; rwa [show (-1 : ℤ) + 1 = 0 by rfl] at ha)).elim (fun hgt0 => (Int.lt_or_eq_of_le (show (1 : ℤ) ≤ a from by have ha := Int.add_one_le_of_lt hgt0; rwa [show (0 : ℤ) + 1 = 1 by rfl] at ha)).elim (fun hgt1p => False.elim (by have hc := hsq4 a (by have ha := Int.add_one_le_of_lt hgt1p; rwa [show (1 : ℤ) + 1 = 2 by rfl] at ha); rw [h] at hc; cases hc)) fun heq1p => Or.inl heq1p.symm) fun heq0 => False.elim (by rw [← heq0] at h; cases h)) fun heq1 => Or.inr heq1.symm) fun heq2 => False.elim (by rw [← heq2] at h; cases h)⟩
  · have h22 : Nat.xgcd 2 2 = (1, 0) := (by unfold Nat.xgcd; rw [Nat.xgcdAux_rec (Nat.succ_pos 1), show (2 % Nat.succ 1 : ℕ) = 0 from rfl, Nat.xgcd_zero_left]); have h21 : Nat.xgcd 2 1 = (0, 1) := (by unfold Nat.xgcd; rw [Nat.xgcdAux_rec (Nat.succ_pos 1), show (1 % Nat.succ 1 : ℕ) = 1 from rfl, Nat.xgcdAux_rec (Nat.succ_pos 0), show (Nat.succ 1 % Nat.succ 0 : ℕ) = 0 from rfl, Nat.xgcd_zero_left]; rfl); have h42 : Nat.xgcd 4 2 = (0, 1) := (by unfold Nat.xgcd; rw [Nat.xgcdAux_rec (Nat.succ_pos 3), show (2 % Nat.succ 3 : ℕ) = 2 from rfl, Nat.xgcdAux_rec (Nat.succ_pos 1), show (Nat.succ 3 % Nat.succ 1 : ℕ) = 0 from rfl, Nat.xgcd_zero_left]; rfl); have h23 : Nat.xgcd 2 3 = (-1, 1) := (by unfold Nat.xgcd; rw [Nat.xgcdAux_rec (Nat.succ_pos 1), show (3 % Nat.succ 1 : ℕ) = 1 from rfl, Nat.xgcdAux_rec (Nat.succ_pos 0), show (Nat.succ 1 % Nat.succ 0 : ℕ) = 0 from rfl, Nat.xgcd_zero_left]; rfl)
    have hg22 : Int.gcd ((2 : ℕ) : ℤ) ((2 : ℕ) : ℤ) = 2 := (by rw [Int.gcd_def, Int.natAbs_natCast]; rfl); have hg42 : Int.gcd ((4 : ℕ) : ℤ) ((2 : ℕ) : ℤ) = 2 := (by rw [Int.gcd_def, Int.natAbs_natCast]; rfl); have hxA22 : Int.gcdA ((2 : ℕ) : ℤ) ((2 : ℕ) : ℤ) = 1 := (by change Nat.gcdA 2 2 = 1; unfold Nat.gcdA; rw [h22]); have hxB22 : Int.gcdB ((2 : ℕ) : ℤ) ((2 : ℕ) : ℤ) = 0 := (by change Nat.gcdB 2 2 = 0; unfold Nat.gcdB; rw [h22]); have hxA21 : Int.gcdA ((2 : ℕ) : ℤ) ((1 : ℕ) : ℤ) = 0 := (by change Nat.gcdA 2 1 = 0; unfold Nat.gcdA; rw [h21]); have hxB21 : Int.gcdB ((2 : ℕ) : ℤ) ((1 : ℕ) : ℤ) = 1 := (by change Nat.gcdB 2 1 = 1; unfold Nat.gcdB; rw [h21])
    have hxA42 : Int.gcdA ((4 : ℕ) : ℤ) ((2 : ℕ) : ℤ) = 0 := (by change Nat.gcdA 4 2 = 0; unfold Nat.gcdA; rw [h42]); have hxB42 : Int.gcdB ((4 : ℕ) : ℤ) ((2 : ℕ) : ℤ) = 1 := (by change Nat.gcdB 4 2 = 1; unfold Nat.gcdB; rw [h42]); have hxA23 : Int.gcdA ((2 : ℕ) : ℤ) ((3 : ℕ) : ℤ) = -1 := (by change Nat.gcdA 2 3 = -1; unfold Nat.gcdA; rw [h23]); have hxB23 : Int.gcdB ((2 : ℕ) : ℤ) ((3 : ℕ) : ℤ) = 1 := (by change Nat.gcdB 2 3 = 1; unfold Nat.gcdB; rw [h23])
    rw [show idealMul (⟨2, 0, 1⟩ : IdealHNF 23) ⟨2, 0, 1⟩ = ⟨4, 2, 1⟩ by unfold idealMul bezoutCombinePair; dsimp only; rw [show (2 * 1 : ℕ) = 2 from rfl, hg22, hxA22, hxB22, show ((0 * 1 + 0 * 1 : ℕ) : ℤ) + (if 23 % 4 = 3 then 1 else 0) * ((1 * 1 : ℕ) : ℤ) = ((1 : ℕ) : ℤ) from rfl, hxA21, hxB21]; rfl]; unfold idealMul bezoutCombinePair; dsimp only; rw [show (4 * 1 : ℕ) = 4 from rfl, show (2 * 1 : ℕ) = 2 from rfl, hg42, hxA42, hxB42, show ((2 * 1 + 0 * 1 : ℕ) : ℤ) + (if 23 % 4 = 3 then 1 else 0) * ((1 * 1 : ℕ) : ℤ) = ((3 : ℕ) : ℤ) from rfl, hxA23, hxB23]; rfl
theorem io_guard_4_and_5_discrete_pulse_mutation_and_inert_drop :
    (bPulseGauss ⟨2, 1⟩ ⟨3, 4⟩ = 1 ∧ bPulseGauss (⟨2, 1⟩ * ⟨2, 1⟩) ⟨3, 4⟩ = 1 ∧ bPulseGauss ⟨1, 2⟩ ⟨3, 4⟩ = 0 ∧ bPulseGauss (⟨1, 2⟩ * ⟨1, 2⟩) ⟨3, 4⟩ = 0 ∧ gaussFlatten ⟨3, 4⟩ = ⟨-3, -4⟩ ∧ gaussI * ⟨3, 4⟩ = ⟨-4, 3⟩) ∧
    (∀ π : GaussInt, isGaussPrimaryPrime π → ¬ (π.im = 0 ∧ π.re % 4 = 3) → bPulseGauss π ⟨9, 0⟩ = 0 ∧ bPulseGauss π ⟨3, 0⟩ = 0) ∧
    (IsValidIdealHNF 23 ⟨2, 0, 1⟩ ∧ ∀ a b : ℤ, a * a + a * b + 6 * (b * b) ≠ 2) := by
  have hp3 := gaussPrime3_helper; have hp21 := ig_lpf_guard1_norm5_conjugate_tie_breaking.2.2.2.1; have hne21 : (⟨2, 1⟩ : GaussInt) ≠ 0 := fun h0 => by have := congrArg GaussInt.re h0; norm_num at this
  have hbo34 : gaussBigOmega ⟨3, 4⟩ = 2 := by rw [show (⟨3, 4⟩ : GaussInt) = ⟨2, 1⟩ * ⟨2, 1⟩ by ext <;> norm_num, gaussBigOmega_mul hne21 hne21, gaussBigOmega_prime hp21]
  refine ⟨⟨by unfold bPulseGauss bPulseℤ gaussNormSq gaussConj; norm_num, by unfold bPulseGauss bPulseℤ gaussNormSq gaussConj; norm_num, by unfold bPulseGauss bPulseℤ gaussNormSq gaussConj; norm_num, by unfold bPulseGauss bPulseℤ gaussNormSq gaussConj; norm_num, by unfold gaussFlatten gaussQuarterTurnRotor; rw [hbo34]; ext <;> simp [gaussI, pow_two], by ext <;> simp [gaussI]⟩, fun π hπ hni => ?_, d23_valid_prime_ideals_and_exact_mul.1.1, fun a b => (d23_element_nonUFD_counterexample.1 a b).1⟩
  have hπ_ne : π ≠ 0 := (gaussNormSq_pos_iff π).mp (by linarith [hπ.2.1])
  have hnd3 : ¬ (π ∣ ⟨3, 0⟩) := fun hd => hni (by rw [← (hp3.2.2 π hπ.1 hπ.2.1 hd).symm]; exact ⟨rfl, by norm_num⟩)
  exact ⟨(bPulseGauss_eq_zero_iff_not_dvd hπ_ne).mpr fun hd => hnd3 ((isGaussPrimaryPrime_dvd_mul hπ (by simpa [show (⟨9, 0⟩ : GaussInt) = ⟨3, 0⟩ * ⟨3, 0⟩ by ext <;> norm_num] using hd)).elim id id), (bPulseGauss_eq_zero_iff_not_dvd hπ_ne).mpr hnd3⟩
end
end ExactFlickerTheorem.RiemannHypothesis.Research.ImaginaryNativeOmegaAndFlatteningBridge
