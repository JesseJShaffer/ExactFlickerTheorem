module
public import LimitsAndBounds.LPFownershipRules
public import LimitsAndBounds.PseudoLPFownershipRules
public import LimitsAndBounds.GPFownershipRules
public import LimitsAndBounds.PseudoGPFownershipRules
public import LimitsAndBounds.PrimorialLittleOmegaAndLPFGPFHistoryBounds
public import RiemannHypothesis.Research.ImaginaryCubePhaseFTDMAndExactFlickerBridge
set_option autoImplicit false
namespace ExactFlickerTheorem.RiemannHypothesis.Research.ImaginaryLPFGPFOwnershipRulesBridge
@[expose] public section

open scoped Classical
open ExactFlickerTheorem.Topologies.Domains.SignedIntegerDomains
open ExactFlickerTheorem.Topologies.Domains.NaturalNumbers (isqrtExec isqrtExec_spec)
open ExactFlickerTheorem.ExactSpecies.PrimeEX.PrimeExDefinitions (linExp sqExp cbExp sqInd sharedInd)
open ExactFlickerTheorem.ExactSpecies.ExactSpecies_canonicalDefinitions (ExactSpecies14 classify5Tuple)
open ExactFlickerTheorem.ExactSpecies.PseudoExactSpeciesDefinitions (PseudoSpecies9 presenceCoarse9Of)
open ExactFlickerTheorem.ExactSpecies.RSC_canonicalDefinitions (IndexedRSC5Tuple)
open ExactFlickerTheorem.RiemannHypothesis.Research.ImaginaryModularSignatureAndSpeciesBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.GaussianSpeciesRSCAndHNFBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.ImaginaryCubePhaseFTDMAndExactFlickerBridge

/-! # 2D Imaginary LPF / GPF & Pseudo-Ownership Rules Bridge (`LAW-4` Pure Discrete) -/
-- HELPERS: GAUSSIAN UNITS, CANCELLATION, BEZOUT, EUCLID & LIST EXTREMUM
private lemma gauss_mul_conj_eq_local (π : GaussInt) : π * gaussConj π = ⟨gaussNormSq π, 0⟩ := by
  ext <;> [ (simp [gaussConj, gaussNormSq]); (simp [gaussConj]; ring) ]
private lemma gauss_mul_left_cancel {a b c : GaussInt} (ha : a ≠ 0) (h : a * b = a * c) : b = c :=
  sub_eq_zero.mp ((eq_zero_or_eq_zero_of_mul_eq_zero (by rw [mul_sub, h, sub_self])).resolve_left ha)
private lemma gaussNormSq_eq_one_iff_local (u : GaussInt) :
    gaussNormSq u = 1 ↔ u = 1 ∨ u = -1 ∨ u = gaussI ∨ u = -gaussI := by
  refine ⟨fun hu => ?_, fun h => by rcases h with rfl | rfl | rfl | rfl <;> simp [gaussNormSq, gaussI]⟩
  obtain ⟨⟨a, b⟩, rfl⟩ := gaussUnit_eq_cubePhaseUnit hu; cases a <;> cases b <;> simp [cubePhaseUnit]
private lemma gaussUnit_eq_one_of_Q1 {u x y : GaussInt} (hx : gaussInPrimaryQ1 x) (hy : gaussInPrimaryQ1 y)
    (hu : gaussNormSq u = 1) (heq : x = u * y) : u = 1 := by
  rcases (gaussNormSq_eq_one_iff_local u).mp hu with rfl | rfl | rfl | rfl
  · rfl
  · exfalso; have hre := hx.1; rw [heq] at hre; simp at hre; linarith [hy.1]
  · exfalso; have hre := hx.1; rw [heq] at hre; simp [gaussI] at hre; linarith [hy.2]
  · exfalso; have him := hx.2; rw [heq] at him; simp [gaussI] at him; linarith [hy.1]
private lemma gaussInPrimaryQ1_ne_zero {z : GaussInt} (hz : gaussInPrimaryQ1 z) : z ≠ 0 :=
  fun h0 => by have hre := hz.1; rw [h0] at hre; simp at hre
private lemma gaussNormSq_dvd_of_dvd {a b : GaussInt} (h : a ∣ b) : gaussNormSq a ∣ gaussNormSq b := by
  rcases h with ⟨c, rfl⟩; exact ⟨gaussNormSq c, gaussNormSq_mul a c⟩
private lemma gaussNormSq_le_of_dvd {a b : GaussInt} (hb : b ≠ 0) (h : a ∣ b) : gaussNormSq a ≤ gaussNormSq b := by
  rcases h with ⟨c, rfl⟩; have hc1 : 1 ≤ gaussNormSq c := (gaussNormSq_pos_iff c).mpr fun h0 => hb (by rw [h0, mul_zero])
  rw [gaussNormSq_mul]; nlinarith [gaussNormSq_nonneg a]
private lemma gaussNormSq_pow_local (z : GaussInt) (k : ℕ) : gaussNormSq (z ^ k) = gaussNormSq z ^ k := by
  induction k with | zero => simp [gaussNormSq] | succ m ih => rw [pow_succ, gaussNormSq_mul, ih, pow_succ]
private lemma gaussNormSq_toNat_mul (a b : GaussInt) : (gaussNormSq (a * b)).toNat = (gaussNormSq a).toNat * (gaussNormSq b).toNat := by
  rw [gaussNormSq_mul, Int.toNat_mul (gaussNormSq_nonneg _) (gaussNormSq_nonneg _)]
private lemma gaussUnit_dvd_iff {u α β : GaussInt} (hu : gaussNormSq u = 1) (hα : α = u * β) : ∀ δ : GaussInt, δ ∣ α ↔ δ ∣ β := by
  have huc : u * gaussConj u = 1 := by rw [gauss_mul_conj_eq_local, hu]; rfl
  intro δ; refine ⟨fun ⟨k, hk⟩ => ⟨k * gaussConj u, by calc β = (u * gaussConj u) * β := by rw [huc, one_mul]
    _ = δ * (k * gaussConj u) := by rw [show (u * gaussConj u) * β = (u * β) * gaussConj u by ring, ← hα, hk]; ring⟩, fun ⟨k, hk⟩ => ⟨u * k, by rw [hα, hk]; ring⟩⟩
private lemma gauss_bezout_aux : ∀ (n : ℕ) (x y : GaussInt), (gaussNormSq y).toNat = n → ∃ g u v : GaussInt, g ∣ x ∧ g ∣ y ∧ g = u * x + v * y := by
  intro n; induction n using Nat.strong_induction_on with | ind n ih =>
    intro x y hn; refine (Classical.em (y = 0)).elim (fun hy => by subst hy; exact ⟨x, 1, 0, dvd_refl x, dvd_zero x, by ring⟩) fun hy => ?_
    set sig := gaussQRSignature x y; have hrec := gaussQRSignature_reconstruct hy (α := x); have hbd := gaussQRSignature_normSq_bound x y
    have hlt : (gaussNormSq sig.remainder).toNat < n := by
      rw [← hn, ← Int.ofNat_lt, Int.toNat_of_nonneg (gaussNormSq_nonneg _), Int.toNat_of_nonneg ((gaussNormSq_pos_iff y).mpr hy).le]
      linarith [gaussNormSq_nonneg sig.remainder, (gaussNormSq_pos_iff y).mpr hy]
    obtain ⟨g, u', v', hgy, hgr, hlin⟩ := ih _ hlt y sig.remainder rfl
    exact ⟨g, v', u' - v' * sig.quotient, hrec ▸ dvd_add (dvd_mul_of_dvd_right hgy _) hgr, hgy,
      by rw [hlin, show sig.remainder = x - sig.quotient * y by dsimp only [sig]; linear_combination hrec]; ring⟩
theorem isGaussPrimaryPrime_dvd_mul {π a b : GaussInt} (hπ : isGaussPrimaryPrime π) (hdvd : π ∣ a * b) : π ∣ a ∨ π ∣ b := by
  refine (Classical.em (π ∣ a)).elim Or.inl fun ha => Or.inr ?_
  obtain ⟨g, u, v, hgπ, hgW, hlin⟩ := gauss_bezout_aux (gaussNormSq a).toNat π a rfl
  have hg_ne : g ≠ 0 := fun h0 => (gaussNormSq_pos_iff π).mp (by linarith [hπ.2.1]) (by rw [h0, zero_dvd_iff] at hgπ; exact hgπ)
  have hdec := gaussPrimaryDecompose hg_ne; set g₁ := gaussPrimaryPart g
  have hg₁_ns : gaussNormSq g₁ = gaussNormSq g := by have := congrArg gaussNormSq hdec.2.2; rw [gaussNormSq_mul, hdec.1, one_mul] at this; exact this
  have hg1 : gaussNormSq g = 1 := by
    by_contra hne; have hp := (gaussNormSq_pos_iff g).mpr hg_ne
    have hg1_d : g₁ ∣ g := ⟨gaussPrimaryUnit g, (mul_comm (gaussPrimaryUnit g) g₁ ▸ hdec.2.2).symm⟩
    have hπ_eq : g₁ = π := hπ.2.2 g₁ hdec.2.1 (by rw [hg₁_ns]; by_contra hlt; exact hne (by linarith)) (dvd_trans hg1_d hgπ)
    exact ha (dvd_trans (hπ_eq ▸ hg1_d) hgW)
  have huv : (u * gaussConj g) * π + (v * gaussConj g) * a = 1 := by
    rw [show (u * gaussConj g) * π + (v * gaussConj g) * a = (u * π + v * a) * gaussConj g by ring, ← hlin, gauss_mul_conj_eq_local, hg1]; rfl
  rcases hdvd with ⟨k, hk⟩; refine ⟨u * gaussConj g * b + v * gaussConj g * k, ?_⟩
  calc b = b * ((u * gaussConj g) * π + (v * gaussConj g) * a) := by rw [huv, mul_one]
    _ = π * (u * gaussConj g * b) + v * gaussConj g * (a * b) := by ring
    _ = π * (u * gaussConj g * b + v * gaussConj g * k) := by rw [hk]; ring
private lemma isGaussPrimaryPrime_dvd_pow {π q : GaussInt} (hπ : isGaussPrimaryPrime π) (e : ℕ) (hd : π ∣ q ^ e) : π ∣ q := by
  induction e with
  | zero => exfalso; have hns : gaussNormSq π ∣ 1 := by simpa [gaussNormSq] using gaussNormSq_dvd_of_dvd (by simpa using hd : π ∣ (1 : GaussInt))
            linarith [hπ.2.1, Int.le_of_dvd one_pos hns]
  | succ e ih => rw [pow_succ] at hd; exact (isGaussPrimaryPrime_dvd_mul hπ hd).elim ih id
private lemma isGaussPrimaryPrime_dvd_list_prod {π : GaussInt} (hπ : isGaussPrimaryPrime π) :
    ∀ ls : List (GaussInt × ℕ), π ∣ (ls.map (fun pe => pe.1 ^ pe.2)).prod → ∃ pe ∈ ls, π ∣ pe.1
  | [], hd => by exfalso; have hns : gaussNormSq π ∣ 1 := by simpa [gaussNormSq] using gaussNormSq_dvd_of_dvd (by simpa using hd : π ∣ (1 : GaussInt))
                 linarith [hπ.2.1, Int.le_of_dvd one_pos hns]
  | pe :: rest, hd => by
      rw [List.map_cons, List.prod_cons] at hd; rcases isGaussPrimaryPrime_dvd_mul hπ hd with h1 | h2
      · exact ⟨pe, List.mem_cons_self, isGaussPrimaryPrime_dvd_pow hπ pe.2 h1⟩
      · obtain ⟨q, hq, hdq⟩ := isGaussPrimaryPrime_dvd_list_prod hπ rest h2; exact ⟨q, List.mem_cons_of_mem pe hq, hdq⟩
private lemma exists_gaussPrimaryPrime_dvd_aux : ∀ (n : ℕ) (z : GaussInt), (gaussNormSq z).toNat = n → gaussInPrimaryQ1 z → 2 ≤ gaussNormSq z → ∃ π : GaussInt, isGaussPrimaryPrime π ∧ π ∣ z := by
  intro n; induction n using Nat.strong_induction_on with | ind n ih =>
    intro z hn hzQ hz2; refine (Classical.em (isGaussPrimaryPrime z)).elim (fun hpr => ⟨z, hpr, dvd_refl z⟩) fun hpr => ?_
    have hnot : ¬ ∀ δ, gaussInPrimaryQ1 δ → 2 ≤ gaussNormSq δ → gaussNormSq δ * gaussNormSq δ ≤ gaussNormSq z → ¬ (δ ∣ z) := fun hall => hpr ((gaussPrime_iff_squareCutoff hzQ hz2).mpr hall)
    obtain ⟨δ, hnot⟩ := Classical.not_forall.mp hnot; obtain ⟨hδQ, hnot⟩ := Classical.not_forall.mp hnot; obtain ⟨hδ2, hnot⟩ := Classical.not_forall.mp hnot; obtain ⟨_, hdvd_not⟩ := Classical.not_forall.mp hnot
    have hdvd : δ ∣ z := Classical.not_not.mp hdvd_not; have hδ_lt : gaussNormSq δ < gaussNormSq z := by nlinarith
    obtain ⟨π, hπ, hπδ⟩ := ih _ (by rw [← hn, ← Int.ofNat_lt, Int.toNat_of_nonneg (by linarith), Int.toNat_of_nonneg (by linarith)]; exact hδ_lt) δ rfl hδQ hδ2
    exact ⟨π, hπ, dvd_trans hπδ hdvd⟩
private lemma gaussLexLE_trans {a b c : GaussInt} (hab : gaussLexLE a b) (hbc : gaussLexLE b c) : gaussLexLE a c :=
  hab.elim (fun h1 => hbc.elim (fun h2 => Or.inl (gaussLexLT_trans h1 h2)) (fun h => h ▸ Or.inl h1)) (fun h => h ▸ hbc)
private lemma gaussLexLE_total (a b : GaussInt) : gaussLexLE a b ∨ gaussLexLE b a := by
  rcases gaussLexLT_trichotomy a b with h | rfl | h <;> [exact Or.inl (Or.inl h); exact Or.inl (Or.inr rfl); exact Or.inr (Or.inl h)]
private lemma gaussLexLE_norm_le {a b : GaussInt} (h : gaussLexLE a b) : gaussNormSq a ≤ gaussNormSq b := by
  rcases h with (hlt | ⟨heq, _⟩) | rfl <;> [exact hlt.le; exact heq.le; exact le_rfl]
private lemma finset_exists_gaussLex_extremum (R : GaussInt → GaussInt → Prop) (h_refl : ∀ x, R x x) (h_tot : ∀ x y, R x y ∨ R y x) (h_tr : ∀ x y z, R x y → R y z → R x z)
    (S : Finset GaussInt) (hne : S.Nonempty) : ∃ π ∈ S, ∀ q ∈ S, R π q := by
  induction S using Finset.induction_on with | empty => exact False.elim (Finset.not_nonempty_empty hne) | @insert a s _ ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · exact ⟨a, Finset.mem_singleton_self a, fun q hq => (Finset.mem_singleton.mp hq) ▸ h_refl a⟩
    · obtain ⟨π, hπs, hπm⟩ := ih hs; rcases h_tot a π with h | h
      · exact ⟨a, Finset.mem_insert_self a s, fun q hq => (Finset.mem_insert.mp hq).elim (· ▸ h_refl a) (fun hqs => h_tr a π q h (hπm q hqs))⟩
      · exact ⟨π, Finset.mem_insert_of_mem hπs, fun q hq => (Finset.mem_insert.mp hq).elim (· ▸ h) (hπm q)⟩
private lemma list_eq_append_last {α : Type*} (l : List α) (h : l ≠ []) : ∃ pre x, l = pre ++ [x] := by
  induction l with
  | nil => exact absurd rfl h
  | cons a as ih => cases as with | nil => exact ⟨[], a, rfl⟩ | cons b bs => obtain ⟨pre, y, heq⟩ := ih (by simp); exact ⟨a :: pre, y, by rw [heq]; rfl⟩
private lemma pairwise_append_last {α : Type*} {R : α → α → Prop} (l : List α) (x : α) (h : (l ++ [x]).Pairwise R) : l.Pairwise R ∧ ∀ y ∈ l, R y x := by
  induction l with
  | nil => exact ⟨List.Pairwise.nil, fun _ hm => by simp at hm⟩
  | cons a as ih =>
      obtain ⟨ha, has⟩ := List.pairwise_cons.mp h; obtain ⟨has', hax⟩ := ih has
      exact ⟨List.pairwise_cons.mpr ⟨fun y hy => ha y (List.mem_append_left [x] hy), has'⟩, fun y hy => (List.mem_cons.mp hy).elim (· ▸ ha x (List.mem_append_right as List.mem_cons_self)) (hax y)⟩

-- SECTION 1: `IG-LPF-1..5` (NORM- & LEX-ORDERED GAUSSIAN PRIMARY LPF)
def IsGaussLPF (π α : GaussInt) : Prop := isGaussPrimaryPrime π ∧ π ∣ α ∧ ∀ q : GaussInt, isGaussPrimaryPrime q → q ∣ α → gaussLexLE π q
def gaussSigProd (fs : List (GaussInt × ℕ)) : GaussInt := (fs.map (fun pe => pe.1 ^ pe.2)).prod
def IsGaussPrimaryFactorization (α : GaussInt) (fs : List (GaussInt × ℕ)) : Prop :=
  fs.Pairwise (fun a b => gaussLexLT a.1 b.1) ∧ (∀ pe ∈ fs, isGaussPrimaryPrime pe.1 ∧ 1 ≤ pe.2) ∧ ∃ u : GaussInt, gaussNormSq u = 1 ∧ α = u * gaussSigProd fs
private lemma gaussSigProd_ne_zero (fs : List (GaussInt × ℕ)) (hspec : ∀ pe ∈ fs, isGaussPrimaryPrime pe.1 ∧ 1 ≤ pe.2) : gaussSigProd fs ≠ 0 := by
  induction fs with
  | nil => intro h0; have hre := congrArg GaussInt.re h0; simp [gaussSigProd] at hre
  | cons pe rest ih => unfold gaussSigProd; rw [List.map_cons, List.prod_cons]; exact mul_ne_zero (pow_ne_zero pe.2 ((gaussNormSq_pos_iff pe.1).mp (by linarith [(hspec pe List.mem_cons_self).1.2.1]))) (ih fun q hq => hspec q (List.mem_cons_of_mem pe hq))
private lemma gauss_factorization_ne_zero {α : GaussInt} {fs : List (GaussInt × ℕ)} (hfac : IsGaussPrimaryFactorization α fs) : α ≠ 0 := by
  obtain ⟨_, hspec, u, hu, hα⟩ := hfac; rw [hα]; exact mul_ne_zero ((gaussNormSq_pos_iff u).mp (by linarith)) (gaussSigProd_ne_zero fs hspec)
theorem isGaussLPF_unique {π₁ π₂ α : GaussInt} (h₁ : IsGaussLPF π₁ α) (h₂ : IsGaussLPF π₂ α) : π₁ = π₂ :=
  gaussLexLE_antisymm (h₁.2.2 π₂ h₂.1 h₂.2.1) (h₂.2.2 π₁ h₁.1 h₁.2.1)
private noncomputable def primaryDivisorFinset (α : GaussInt) : Finset GaussInt :=
  ((Finset.Icc (1 : ℤ) (gaussNormSq α) ×ˢ Finset.Icc (0 : ℤ) (gaussNormSq α)).image (fun p => (⟨p.1, p.2⟩ : GaussInt))).filter (fun q => isGaussPrimaryPrime q ∧ q ∣ α)
private lemma exists_mem_primaryDivisorFinset {α : GaussInt} (h2 : 2 ≤ gaussNormSq α) :
    (primaryDivisorFinset α).Nonempty ∧ ∀ q : GaussInt, isGaussPrimaryPrime q → q ∣ α → q ∈ primaryDivisorFinset α := by
  have hα : α ≠ 0 := (gaussNormSq_pos_iff α).mp (by linarith)
  have hmem : ∀ q : GaussInt, isGaussPrimaryPrime q → q ∣ α → q ∈ primaryDivisorFinset α := fun q hq hqd => by
    have hle : q.re * q.re + q.im * q.im ≤ gaussNormSq α := gaussNormSq_le_of_dvd hα hqd
    have hr1 : 1 ≤ q.re := Int.add_one_le_of_lt hq.1.1; have hi0 : 0 ≤ q.im := hq.1.2
    have hre_le : q.re ≤ gaussNormSq α := by nlinarith [mul_self_nonneg q.im]
    have him_le : q.im ≤ gaussNormSq α := (eq_or_lt_of_le hi0).elim (fun him0 => by rw [← him0]; exact gaussNormSq_nonneg α) (fun hip => by have := Int.add_one_le_of_lt hip; nlinarith [mul_self_nonneg q.re])
    exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨(q.re, q.im), Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hr1, hre_le⟩, Finset.mem_Icc.mpr ⟨hi0, him_le⟩⟩, by ext <;> rfl⟩, hq, hqd⟩
  have hdec := gaussPrimaryDecompose hα; have hns : gaussNormSq (gaussPrimaryPart α) = gaussNormSq α := by have := congrArg gaussNormSq hdec.2.2; rw [gaussNormSq_mul, hdec.1, one_mul] at this; exact this
  obtain ⟨π₀, hπ₀, hπ₀d⟩ := exists_gaussPrimaryPrime_dvd_aux _ (gaussPrimaryPart α) rfl hdec.2.1 (hns ▸ h2)
  exact ⟨⟨π₀, hmem π₀ hπ₀ (dvd_trans hπ₀d ⟨gaussPrimaryUnit α, (mul_comm (gaussPrimaryUnit α) (gaussPrimaryPart α) ▸ hdec.2.2).symm⟩)⟩, hmem⟩
theorem exists_isGaussLPF {α : GaussInt} (h2 : 2 ≤ gaussNormSq α) : ∃ π : GaussInt, IsGaussLPF π α := by
  obtain ⟨hne, hmem⟩ := exists_mem_primaryDivisorFinset h2
  obtain ⟨π, hπ_mem, hπ_min⟩ := finset_exists_gaussLex_extremum gaussLexLE (fun _ => Or.inr rfl) gaussLexLE_total (fun _ _ _ => gaussLexLE_trans) (primaryDivisorFinset α) hne
  obtain ⟨_, hπ_pr, hπ_dvd⟩ := Finset.mem_filter.mp hπ_mem; exact ⟨π, hπ_pr, hπ_dvd, fun q hq_pr hq_dvd => hπ_min q (hmem q hq_pr hq_dvd)⟩
theorem isGaussLPF_of_factorization_head {α π : GaussInt} {e : ℕ} {rest : List (GaussInt × ℕ)} (hfac : IsGaussPrimaryFactorization α ((π, e) :: rest)) : IsGaussLPF π α := by
  obtain ⟨hpw, hspec, u, hu, hα⟩ := hfac; obtain ⟨hπ_pr, he1⟩ := hspec (π, e) List.mem_cons_self
  have hπ_dvd : π ∣ gaussSigProd ((π, e) :: rest) := by unfold gaussSigProd; rw [List.map_cons, List.prod_cons]; exact dvd_mul_of_dvd_left (dvd_pow_self π (by linarith)) _
  refine ⟨hπ_pr, (gaussUnit_dvd_iff hu hα π).mpr hπ_dvd, fun q hq_pr hqd => ?_⟩
  obtain ⟨pe, hpe_mem, hq_dvd_pe⟩ := isGaussPrimaryPrime_dvd_list_prod hq_pr _ ((gaussUnit_dvd_iff hu hα q).mp hqd)
  have hq_eq : q = pe.1 := (hspec pe hpe_mem).1.2.2 q hq_pr.1 hq_pr.2.1 hq_dvd_pe
  exact (List.mem_cons.mp hpe_mem).elim (fun heq => by rw [hq_eq, heq]; exact Or.inr rfl) (fun hrest => by rw [hq_eq]; exact Or.inl ((List.pairwise_cons.mp hpw).1 pe hrest))
theorem exists_isGaussPrimaryFactorization : ∀ (n : ℕ) (α : GaussInt), (gaussNormSq α).toNat = n → 1 ≤ gaussNormSq α → ∃ fs : List (GaussInt × ℕ), IsGaussPrimaryFactorization α fs := by
  intro n; induction n using Nat.strong_induction_on with | ind n ih =>
    intro α hn hα1; rcases eq_or_lt_of_le hα1 with h1 | hgt1
    · exact ⟨[], List.Pairwise.nil, fun _ hm => by simp at hm, ⟨α, h1.symm, by simp [gaussSigProd]⟩⟩
    · obtain ⟨π, hπ_lpf⟩ := exists_isGaussLPF (by linarith : 2 ≤ gaussNormSq α); rcases hπ_lpf.2.1 with ⟨β, hαβ⟩
      have hβ_ne : β ≠ 0 := fun h0 => (gaussNormSq_pos_iff α).mp (by linarith) (by rw [hαβ, h0, mul_zero])
      have hdec := gaussPrimaryDecompose hβ_ne; set β₁ := gaussPrimaryPart β
      have hβ₁_ns : gaussNormSq β₁ = gaussNormSq β := by have := congrArg gaussNormSq hdec.2.2; rw [gaussNormSq_mul, hdec.1, one_mul] at this; exact this
      have hns_eq : gaussNormSq α = gaussNormSq π * gaussNormSq β₁ := by rw [hαβ, gaussNormSq_mul, hβ₁_ns]
      have hlt : (gaussNormSq β₁).toNat < n := by rw [← hn, ← Int.ofNat_lt, Int.toNat_of_nonneg (gaussNormSq_nonneg _), Int.toNat_of_nonneg (gaussNormSq_nonneg _), hns_eq]; nlinarith [hπ_lpf.1.2.1, (gaussNormSq_pos_iff β₁).mpr (gaussInPrimaryQ1_ne_zero hdec.2.1)]
      obtain ⟨fs', hpw', hspec', u', hu', hβ'⟩ := ih _ hlt β₁ rfl ((gaussNormSq_pos_iff β₁).mpr (gaussInPrimaryQ1_ne_zero hdec.2.1))
      set u := gaussPrimaryUnit β * u'; have hu_ns : gaussNormSq u = 1 := by unfold u; rw [gaussNormSq_mul, hdec.1, hu', one_mul]
      have hα_prod : α = u * (π * gaussSigProd fs') := by rw [hαβ]; (conv_lhs => rw [← hdec.2.2, hβ']); dsimp only [u]; ring
      cases fs' with
      | nil => exact ⟨[(π, 1)], List.pairwise_cons.mpr ⟨fun _ hm => by simp at hm, List.Pairwise.nil⟩, fun pe hpe => by rw [List.mem_singleton.mp hpe]; exact ⟨hπ_lpf.1, le_rfl⟩, u, hu_ns, by simpa [gaussSigProd] using hα_prod⟩
      | cons hd tl =>
        rcases hd with ⟨π', e'⟩; have hπ'_lpf := isGaussLPF_of_factorization_head ⟨hpw', hspec', u', hu', hβ'⟩
        have hβ1_d_α : β₁ ∣ α := ⟨gaussPrimaryUnit β * π, by rw [hαβ]; (conv_lhs => rw [← hdec.2.2]); ring⟩
        rcases hπ_lpf.2.2 π' hπ'_lpf.1 (dvd_trans hπ'_lpf.2.1 hβ1_d_α) with hlt_π | rfl
        · exact ⟨(π, 1) :: (π', e') :: tl, List.pairwise_cons.mpr ⟨fun pe hpe => (List.mem_cons.mp hpe).elim (· ▸ hlt_π) (fun htl => gaussLexLT_trans hlt_π ((List.pairwise_cons.mp hpw').1 pe htl)), hpw'⟩, fun pe hpe => (List.mem_cons.mp hpe).elim (· ▸ ⟨hπ_lpf.1, le_rfl⟩) (hspec' pe), u, hu_ns, by simpa [gaussSigProd] using hα_prod⟩
        · refine ⟨(π, e' + 1) :: tl, List.pairwise_cons.mpr (List.pairwise_cons.mp hpw'), fun pe hpe => (List.mem_cons.mp hpe).elim (by rintro rfl; exact ⟨hπ_lpf.1, by linarith⟩) (fun htl => hspec' pe (List.mem_cons_of_mem _ htl)), u, hu_ns, ?_⟩
          unfold gaussSigProd at hα_prod ⊢; simp only [List.map_cons, List.prod_cons, pow_succ'] at hα_prod ⊢; linear_combination hα_prod
private lemma factor_head_exp_ge {π : GaussInt} {e₁ e₂ : ℕ} {r₁ r₂ : List (GaussInt × ℕ)} {u₁ u₂ : GaussInt}
    (hπ : isGaussPrimaryPrime π) (hu₁ : gaussNormSq u₁ = 1) (hpw1 : ((π, e₁) :: r₁).Pairwise (fun a b => gaussLexLT a.1 b.1))
    (hspec1 : ∀ pe ∈ (π, e₁) :: r₁, isGaussPrimaryPrime pe.1 ∧ 1 ≤ pe.2) (heq : u₁ * (π ^ e₁ * gaussSigProd r₁) = u₂ * (π ^ e₂ * gaussSigProd r₂)) : e₂ ≤ e₁ := by
  by_contra hlt; obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt (Nat.lt_of_not_ge hlt); subst hd
  have huc₁ : u₁ * gaussConj u₁ = 1 := by rw [gauss_mul_conj_eq_local, hu₁]; rfl
  have hrem : u₁ * gaussSigProd r₁ = u₂ * π ^ (d + 1) * gaussSigProd r₂ := gauss_mul_left_cancel (pow_ne_zero e₁ ((gaussNormSq_pos_iff π).mp (by linarith [hπ.2.1]))) (by rw [show π ^ e₁ * (u₁ * gaussSigProd r₁) = u₁ * (π ^ e₁ * gaussSigProd r₁) by ring, heq, add_assoc, pow_add]; ring)
  obtain ⟨pe, hpe, hπpe⟩ := isGaussPrimaryPrime_dvd_list_prod hπ r₁ ⟨gaussConj u₁ * u₂ * π ^ d * gaussSigProd r₂, by change gaussSigProd r₁ = _; rw [← one_mul (gaussSigProd r₁), ← huc₁, mul_comm u₁ (gaussConj u₁), mul_assoc, hrem, pow_succ]; ring⟩
  exact gaussLexLT_irrefl π (((hspec1 pe (List.mem_cons_of_mem _ hpe)).1.2.2 π hπ.1 hπ.2.1 hπpe) ▸ (List.pairwise_cons.mp hpw1).1 pe hpe)
theorem isGaussPrimaryFactorization_unique : ∀ (fs₁ fs₂ : List (GaussInt × ℕ)) (α : GaussInt), IsGaussPrimaryFactorization α fs₁ → IsGaussPrimaryFactorization α fs₂ → fs₁ = fs₂
  | [], [], _, _, _ => rfl
  | [], _ :: _, α, h1, h2 => by
      exfalso; obtain ⟨_, _, u₁, hu₁, hα₁⟩ := h1; have hα_ns : gaussNormSq α = 1 := by rw [hα₁, gaussNormSq_mul, hu₁]; simp [gaussSigProd, gaussNormSq]
      have hπ₂ := isGaussLPF_of_factorization_head h2; linarith [hπ₂.1.2.1, gaussNormSq_le_of_dvd ((gaussNormSq_pos_iff α).mp (by linarith)) hπ₂.2.1]
  | _ :: _, [], α, h1, h2 => by
      exfalso; obtain ⟨_, _, u₂, hu₂, hα₂⟩ := h2; have hα_ns : gaussNormSq α = 1 := by rw [hα₂, gaussNormSq_mul, hu₂]; simp [gaussSigProd, gaussNormSq]
      have hπ₁ := isGaussLPF_of_factorization_head h1; linarith [hπ₁.1.2.1, gaussNormSq_le_of_dvd ((gaussNormSq_pos_iff α).mp (by linarith)) hπ₁.2.1]
  | (π₁, e₁) :: r₁, (π₂, e₂) :: r₂, α, h1, h2 => by
      have hπ₁ := isGaussLPF_of_factorization_head h1; obtain rfl : π₁ = π₂ := isGaussLPF_unique hπ₁ (isGaussLPF_of_factorization_head h2)
      obtain ⟨hpw1, hspec1, u₁, hu₁, hα₁⟩ := h1; obtain ⟨hpw2, hspec2, u₂, hu₂, hα₂⟩ := h2
      have heq_prod : u₁ * (π₁ ^ e₁ * gaussSigProd r₁) = u₂ * (π₁ ^ e₂ * gaussSigProd r₂) := (show α = u₁ * (π₁ ^ e₁ * gaussSigProd r₁) by simpa [gaussSigProd] using hα₁).symm.trans (by simpa [gaussSigProd] using hα₂)
      obtain rfl : e₁ = e₂ := le_antisymm (factor_head_exp_ge hπ₁.1 hu₂ hpw2 hspec2 heq_prod.symm) (factor_head_exp_ge hπ₁.1 hu₁ hpw1 hspec1 heq_prod)
      have hr_eq : u₁ * gaussSigProd r₁ = u₂ * gaussSigProd r₂ := gauss_mul_left_cancel (pow_ne_zero e₁ ((gaussNormSq_pos_iff π₁).mp (by linarith [hπ₁.1.2.1]))) (by rw [← mul_assoc, mul_comm (π₁ ^ e₁) u₁, mul_assoc, heq_prod]; ring)
      have huc₁ : u₁ * gaussConj u₁ = 1 := by rw [gauss_mul_conj_eq_local, hu₁]; rfl
      have hc_ns : gaussNormSq (gaussConj u₁) = 1 := by unfold gaussNormSq gaussConj; simpa [gaussNormSq] using hu₁
      rw [isGaussPrimaryFactorization_unique r₁ r₂ (gaussSigProd r₁) ⟨(List.pairwise_cons.mp hpw1).2, fun pe hpe => hspec1 pe (List.mem_cons_of_mem _ hpe), ⟨1, by simp [gaussNormSq], by ring⟩⟩
        ⟨(List.pairwise_cons.mp hpw2).2, fun pe hpe => hspec2 pe (List.mem_cons_of_mem _ hpe), ⟨gaussConj u₁ * u₂, by rw [gaussNormSq_mul, hc_ns, hu₂, mul_one], by rw [← one_mul (gaussSigProd r₁), ← huc₁, mul_comm u₁ (gaussConj u₁), mul_assoc, hr_eq]; ring⟩⟩]
/-- **`IG-LPF-1` (Gaussian LPF Factorization & 2-Bit Cube-Phase Unit Restoration):** -/
theorem gaussLPF_mul_cofactor_with_cubePhase {α π : GaussInt} (h2 : 2 ≤ gaussNormSq α) (hlpf : IsGaussLPF π α) :
    ∃ cof : GaussInt, α = π * cof ∧ 1 ≤ gaussNormSq cof ∧ (let p := gaussPrimaryCubePhase cof; let cof_p := gaussPrimaryPart cof; α = cubePhaseUnit p.1 p.2 * π * cof_p ∧ gaussInPrimaryQ1 cof_p) ∧
      (gaussInPrimaryQ1 α → ¬ isGaussPrimaryPrime α → 2 ≤ gaussNormSq cof) := by
  rcases hlpf.2.1 with ⟨cof, hcof⟩; have hcof_ne : cof ≠ 0 := fun h0 => (gaussNormSq_pos_iff α).mp (by linarith) (by rw [hcof, h0, mul_zero])
  refine ⟨cof, hcof, (gaussNormSq_pos_iff cof).mpr hcof_ne, ⟨by rw [hcof]; (conv_lhs => rw [(gaussPrimaryUnit_eq_cubePhaseUnit cof).2 hcof_ne]); ring, (gaussPrimaryDecompose hcof_ne).2.1⟩, fun hαQ hnp => ?_⟩
  by_contra hlt2; have hcof_eq1 : gaussNormSq cof = 1 := by linarith [(gaussNormSq_pos_iff cof).mpr hcof_ne]
  exact hnp ((by rw [hcof, gaussUnit_eq_one_of_Q1 hαQ hlpf.1.1 hcof_eq1 (hcof.trans (mul_comm π cof)), mul_one] : α = π) ▸ hlpf.1)
/-- **`IG-LPF-2` (2D Square Cutoff & Monotone Cofactor LPF):** -/
theorem gaussLPF_square_cutoff {α π cof : GaussInt} (hαQ : gaussInPrimaryQ1 α) (h2 : 2 ≤ gaussNormSq α) (hnp : ¬ isGaussPrimaryPrime α) (hlpf : IsGaussLPF π α) (hfac : α = π * cof) :
    gaussNormSq π * gaussNormSq π ≤ gaussNormSq α ∧ ∀ π' : GaussInt, IsGaussLPF π' (gaussPrimaryPart cof) → gaussLexLE π π' := by
  obtain ⟨cof', hcof', _, _, h2'⟩ := gaussLPF_mul_cofactor_with_cubePhase h2 hlpf
  have hcof2 : 2 ≤ gaussNormSq cof := (gauss_mul_left_cancel ((gaussNormSq_pos_iff π).mp (by linarith [hlpf.1.2.1])) (hfac.symm.trans hcof')) ▸ h2' hαQ hnp
  have hdec := gaussPrimaryDecompose ((gaussNormSq_pos_iff cof).mp (by linarith))
  have hcof_p_ns : gaussNormSq (gaussPrimaryPart cof) = gaussNormSq cof := by have := congrArg gaussNormSq hdec.2.2; rw [gaussNormSq_mul, hdec.1, one_mul] at this; exact this
  obtain ⟨π', hπ'_lpf⟩ := exists_isGaussLPF (hcof_p_ns ▸ hcof2)
  have hcof_d_α : gaussPrimaryPart cof ∣ α := ⟨gaussPrimaryUnit cof * π, by rw [hfac]; (conv_lhs => rw [← hdec.2.2]); ring⟩
  have hπ_le_cof : gaussNormSq π ≤ gaussNormSq cof := (gaussLexLE_norm_le (hlpf.2.2 π' hπ'_lpf.1 (dvd_trans hπ'_lpf.2.1 hcof_d_α))).trans (hcof_p_ns ▸ gaussNormSq_le_of_dvd (gaussInPrimaryQ1_ne_zero hdec.2.1) hπ'_lpf.2.1)
  exact ⟨by rw [hfac, gaussNormSq_mul]; nlinarith [hlpf.1.2.1], fun π'' hπ'' => hlpf.2.2 π'' hπ''.1 (dvd_trans hπ''.2.1 hcof_d_α)⟩
inductive IterGaussLPFPeel : ℕ → GaussInt → GaussInt → Prop where
  | zero (α : GaussInt) : IterGaussLPFPeel 0 α α
  | succ {k : ℕ} {α π β γ : GaussInt} : IsGaussLPF π α → α = π * β → IterGaussLPFPeel k (gaussPrimaryPart β) γ → IterGaussLPFPeel (k + 1) α γ
private lemma gaussNormSq_sigProd_ge_pow : ∀ (fs : List (GaussInt × ℕ)) {π₀ : GaussInt}, (∀ pe ∈ fs, isGaussPrimaryPrime pe.1 ∧ 1 ≤ pe.2 ∧ gaussNormSq π₀ ≤ gaussNormSq pe.1) → gaussNormSq π₀ ^ gaussBigOmegaOf fs ≤ gaussNormSq (gaussSigProd fs)
  | [], _, _ => by simp [gaussBigOmegaOf, gaussSigProd, gaussNormSq]
  | (π, e) :: rest, π₀, hspec => by
      have ih := gaussNormSq_sigProd_ge_pow rest (fun pe hpe => hspec pe (List.mem_cons_of_mem _ hpe)); have hpow := pow_le_pow_left₀ (gaussNormSq_nonneg π₀) (hspec (π, e) List.mem_cons_self).2.2 e
      unfold gaussBigOmegaOf gaussSigProd at ih ⊢; simp only [List.map_cons, List.sum_cons, List.prod_cons, pow_add, gaussNormSq_mul, gaussNormSq_pow_local]
      exact mul_le_mul hpow ih (pow_nonneg (gaussNormSq_nonneg _) _) (pow_nonneg (gaussNormSq_nonneg _) _)
private lemma iterGaussLPFPeel_of_factorization : ∀ (k : ℕ) (α : GaussInt) (fs : List (GaussInt × ℕ)), gaussInPrimaryQ1 α → IsGaussPrimaryFactorization α fs → gaussBigOmegaOf fs = k → IterGaussLPFPeel k α 1
  | 0, α, fs, hαQ, ⟨_, hspec, u, hu, hα⟩, hΩ => by
      rcases fs with _ | ⟨pe, _⟩
      · have hns : gaussNormSq α = 1 := by rw [hα, gaussNormSq_mul, hu]; simp [gaussSigProd, gaussNormSq]
        rw [gaussUnit_eq_one_of_Q1 hαQ ⟨by norm_num, by norm_num⟩ hns (mul_one α).symm]; exact IterGaussLPFPeel.zero 1
      · exfalso; have := (hspec pe List.mem_cons_self).2; unfold gaussBigOmegaOf at hΩ; simp at hΩ; linarith
  | k + 1, α, [], _, _, hΩ => by exfalso; simp [gaussBigOmegaOf] at hΩ
  | k + 1, α, (π, e) :: rest, hαQ, hfac, hΩ => by
      have hlpf := isGaussLPF_of_factorization_head hfac; obtain ⟨hpw, hspec, u, hu, hα⟩ := hfac; obtain ⟨hπ_pr, he1⟩ := hspec (π, e) List.mem_cons_self
      obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, (Nat.sub_add_cancel he1).symm⟩; set β_raw := u * (π ^ e' * gaussSigProd rest)
      have hαβ : α = π * β_raw := by rw [hα]; dsimp only [β_raw]; unfold gaussSigProd; simp only [List.map_cons, List.prod_cons, pow_succ']; ring
      have hβ_ne : β_raw ≠ 0 := fun h0 => gaussInPrimaryQ1_ne_zero hαQ (by rw [hαβ, h0, mul_zero])
      have hdec := gaussPrimaryDecompose hβ_ne; set β := gaussPrimaryPart β_raw
      have huc_b : gaussPrimaryUnit β_raw * gaussConj (gaussPrimaryUnit β_raw) = 1 := by rw [gauss_mul_conj_eq_local, hdec.1]; rfl
      have hβ_raw_inv : β = gaussConj (gaussPrimaryUnit β_raw) * β_raw := by rw [← one_mul β, ← huc_b, mul_comm (gaussPrimaryUnit β_raw), mul_assoc, hdec.2.2]
      have hconj_ns : gaussNormSq (gaussConj (gaussPrimaryUnit β_raw)) = 1 := by unfold gaussNormSq gaussConj; simpa [gaussNormSq] using hdec.1
      set u' := gaussConj (gaussPrimaryUnit β_raw) * u; have hu'_ns : gaussNormSq u' = 1 := by unfold u'; rw [gaussNormSq_mul, hconj_ns, hu, mul_one]
      rcases e' with _ | e''
      · exact IterGaussLPFPeel.succ hlpf hαβ (iterGaussLPFPeel_of_factorization k β rest hdec.2.1 ⟨(List.pairwise_cons.mp hpw).2, fun pe hpe => hspec pe (List.mem_cons_of_mem _ hpe), ⟨u', hu'_ns, by rw [hβ_raw_inv]; dsimp only [β_raw, u']; simp [pow_zero]; ring⟩⟩ (by unfold gaussBigOmegaOf at hΩ ⊢; simp at hΩ ⊢; linarith))
      · exact IterGaussLPFPeel.succ hlpf hαβ (iterGaussLPFPeel_of_factorization k β ((π, e'' + 1) :: rest) hdec.2.1 ⟨List.pairwise_cons.mpr (List.pairwise_cons.mp hpw), fun pe hpe => (List.mem_cons.mp hpe).elim (by rintro rfl; exact ⟨hπ_pr, by linarith⟩) (fun hr => hspec pe (List.mem_cons_of_mem _ hr)), ⟨u', hu'_ns, by rw [hβ_raw_inv]; dsimp only [β_raw, u']; unfold gaussSigProd; simp; ring⟩⟩ (by unfold gaussBigOmegaOf at hΩ ⊢; simp at hΩ ⊢; linarith))
/-- **`IG-LPF-3` & `IG-LPF-4` (Iterated Peel Termination, Power Floor & Signature Reversal):** -/
theorem gaussLPF_iterated_peel_and_signature_reversal {α : GaussInt} {fs : List (GaussInt × ℕ)} (hαQ : gaussInPrimaryQ1 α) (hfac : IsGaussPrimaryFactorization α fs) :
    IterGaussLPFPeel (gaussBigOmegaOf fs) α 1 ∧ (∀ π e rest, fs = (π, e) :: rest → gaussNormSq π ^ gaussBigOmegaOf fs ≤ gaussNormSq α) ∧
    (fs.reverse.map (fun pe => pe.1 ^ pe.2)).prod = gaussSigProd fs ∧ gaussPrimaryPart (gaussSigProd fs) = α := by
  refine ⟨iterGaussLPFPeel_of_factorization (gaussBigOmegaOf fs) α fs hαQ hfac rfl, ?_, by unfold gaussSigProd; rw [List.map_reverse, List.prod_reverse], ?_⟩
  · rintro π e rest rfl; obtain ⟨hpw, hspec, u, hu, hα⟩ := hfac
    have hpow := gaussNormSq_sigProd_ge_pow ((π, e) :: rest) fun pe hpe => by obtain ⟨hpr, he1⟩ := hspec pe hpe; exact (List.mem_cons.mp hpe).elim (by rintro rfl; exact ⟨hpr, he1, le_rfl⟩) (fun hrest => ⟨hpr, he1, gaussLexLE_norm_le (Or.inl ((List.pairwise_cons.mp hpw).1 pe hrest))⟩)
    have hns_α : gaussNormSq (gaussSigProd ((π, e) :: rest)) = gaussNormSq α := by rw [hα, gaussNormSq_mul, hu, one_mul]
    rwa [hns_α] at hpow
  · obtain ⟨_, hspec, u, hu, hα⟩ := hfac; have hdec := gaussPrimaryDecompose (gaussSigProd_ne_zero fs hspec)
    have hα_eq : α = (u * gaussPrimaryUnit (gaussSigProd fs)) * gaussPrimaryPart (gaussSigProd fs) := by rw [hα]; (conv_lhs => rw [← hdec.2.2]); ring
    rw [gaussUnit_eq_one_of_Q1 hαQ hdec.2.1 (by rw [gaussNormSq_mul, hu, hdec.1, one_mul]) hα_eq, one_mul] at hα_eq; exact hα_eq.symm
/-- **`IG-LPF-5` (2D Anchored Voronoi First-Owner Disjoint Sieve Partition):** -/
theorem gaussAnchoredVoronoi_firstOwner_partition (A : GaussInt) (C P_act : Finset GaussInt)
    (hC_comp : ∀ α ∈ C, 2 ≤ gaussNormSq α ∧ ¬ isGaussPrimaryPrime α ∧ ∀ π, isGaussPrimaryPrime π → π ∣ A → ¬ (π ∣ α)) (hP_cov : ∀ α ∈ C, ∃ π ∈ P_act, IsGaussLPF π α) :
    C.card = ∑ π ∈ P_act, (C.filter (fun α => IsGaussLPF π α)).card ∧ (∀ π₁ π₂ : GaussInt, π₁ ≠ π₂ → Disjoint (C.filter (fun α => IsGaussLPF π₁ α)) (C.filter (fun α => IsGaussLPF π₂ α))) ∧
    (∀ π ∈ P_act, (C.filter (fun α => IsGaussLPF π α)).Nonempty → ¬ (π ∣ A)) := by
  have hdisj : (P_act : Set GaussInt).PairwiseDisjoint (fun π => C.filter (fun α => IsGaussLPF π α)) := fun _ _ _ _ hne => Finset.disjoint_filter.mpr fun _ _ h1 h2 => hne (isGaussLPF_unique h1 h2)
  have huni : P_act.biUnion (fun π => C.filter (fun α => IsGaussLPF π α)) = C := by ext α; simp only [Finset.mem_biUnion, Finset.mem_filter]; exact ⟨fun ⟨_, _, hαC, _⟩ => hαC, fun hαC => by obtain ⟨π, hπP, hπ⟩ := hP_cov α hαC; exact ⟨π, hπP, hαC, hπ⟩⟩
  refine ⟨by conv_lhs => rw [← huni, Finset.card_biUnion hdisj], fun _ _ hne => Finset.disjoint_filter.mpr fun _ _ h1 h2 => hne (isGaussLPF_unique h1 h2), fun π _ ⟨α, hα⟩ => ?_⟩
  obtain ⟨hαC, hπ_lpf⟩ := Finset.mem_filter.mp hα; exact fun hdA => (hC_comp α hαC).2.2 π hπ_lpf.1 hdA hπ_lpf.2.1
/-- Bridge to rational `LimitsAndBounds.LPFownershipRules` (`#065`). -/
theorem rational_to_gauss_lpf_bridge {n : ℕ} (hn : 2 ≤ n) :
    LimitsAndBounds.LPFownershipRules.lpfOf n * LimitsAndBounds.LPFownershipRules.lpfCofactor n = n ∧
    ((LimitsAndBounds.LPFownershipRules.lpfCofactor n = 1 ∧ Nat.Prime n) ∨ (LimitsAndBounds.CompositeKnowledgeRules.IsProperComposite n ∧ LimitsAndBounds.LPFownershipRules.lpfOf n ≤ LimitsAndBounds.LPFownershipRules.lpfCofactor n ∧ LimitsAndBounds.LPFownershipRules.lpfOf n * LimitsAndBounds.LPFownershipRules.lpfOf n ≤ n)) ∧
    ∃ fs : List (GaussInt × ℕ), IsGaussPrimaryFactorization ⟨(n : ℤ), 0⟩ fs := by
  obtain ⟨fs, hfs⟩ := exists_isGaussPrimaryFactorization _ ⟨(n : ℤ), 0⟩ rfl (by unfold gaussNormSq; nlinarith)
  refine ⟨LimitsAndBounds.LPFownershipRules.lpfOf_mul_lpfCofactor n, ?_, fs, hfs⟩
  exact (LimitsAndBounds.LPFownershipRules.firstOwned_cofactor_dichotomy_and_roughness hn).1.elim Or.inl fun ⟨hc, hle, _, hsq, _⟩ => Or.inr ⟨hc, hle, hsq⟩

-- SECTION 2: `IG-GPF-1..5` (GAUSSIAN GPF, SHELL PRECURSOR & SPECIES EXTINCTION)
def IsGaussGPF (π α : GaussInt) : Prop := isGaussPrimaryPrime π ∧ π ∣ α ∧ ∀ q : GaussInt, isGaussPrimaryPrime q → q ∣ α → gaussLexLE q π
theorem isGaussGPF_unique {π₁ π₂ α : GaussInt} (h₁ : IsGaussGPF π₁ α) (h₂ : IsGaussGPF π₂ α) : π₁ = π₂ := gaussLexLE_antisymm (h₂.2.2 π₁ h₁.1 h₁.2.1) (h₁.2.2 π₂ h₂.1 h₂.2.1)
theorem exists_isGaussGPF {α : GaussInt} (h2 : 2 ≤ gaussNormSq α) : ∃ π : GaussInt, IsGaussGPF π α := by
  obtain ⟨hne, hmem⟩ := exists_mem_primaryDivisorFinset h2
  obtain ⟨π, hπ_mem, hπ_max⟩ := finset_exists_gaussLex_extremum (fun x y => gaussLexLE y x) (fun _ => Or.inr rfl) (fun x y => gaussLexLE_total y x) (fun _ _ _ h1 h2 => gaussLexLE_trans h2 h1) (primaryDivisorFinset α) hne
  obtain ⟨_, hπ_pr, hπ_dvd⟩ := Finset.mem_filter.mp hπ_mem; exact ⟨π, hπ_pr, hπ_dvd, fun q hq_pr hq_dvd => hπ_max q (hmem q hq_pr hq_dvd)⟩
theorem gaussLPF_le_gaussGPF {α π_l π_g : GaussInt} (hl : IsGaussLPF π_l α) (hg : IsGaussGPF π_g α) : gaussLexLE π_l π_g := hl.2.2 π_g hg.1 hg.2.1
theorem isGaussGPF_of_factorization_last {α π_g : GaussInt} {e_g : ℕ} {pre : List (GaussInt × ℕ)} (hfac : IsGaussPrimaryFactorization α (pre ++ [(π_g, e_g)])) : IsGaussGPF π_g α := by
  obtain ⟨hpw, hspec, u, hu, hα⟩ := hfac; obtain ⟨hπg_pr, he1⟩ := hspec (π_g, e_g) (List.mem_append_right pre List.mem_cons_self)
  have hπg_dvd : π_g ∣ gaussSigProd (pre ++ [(π_g, e_g)]) := by unfold gaussSigProd; rw [List.map_append, List.prod_append]; simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]; exact dvd_mul_of_dvd_right (dvd_pow_self π_g (by linarith)) _
  refine ⟨hπg_pr, (gaussUnit_dvd_iff hu hα π_g).mpr hπg_dvd, fun q hq_pr hqd => ?_⟩
  obtain ⟨pe, hpe_mem, hq_dvd_pe⟩ := isGaussPrimaryPrime_dvd_list_prod hq_pr _ ((gaussUnit_dvd_iff hu hα q).mp hqd); have hq_eq : q = pe.1 := (hspec pe hpe_mem).1.2.2 q hq_pr.1 hq_pr.2.1 hq_dvd_pe
  exact (List.mem_append.mp hpe_mem).elim (fun hpre => by rw [hq_eq]; exact Or.inl ((pairwise_append_last pre (π_g, e_g) hpw).2 pe hpre)) (fun hlast => by rw [List.mem_singleton.mp hlast] at hq_eq; rw [hq_eq]; exact Or.inr rfl)
/-- **`IG-GPF-1` (Cofactor vs. Shell Precursor Disambiguation):** -/
theorem gaussGPF_cofactor_and_shellPrecursor {α π_g : GaussInt} {e_g : ℕ} {pre : List (GaussInt × ℕ)} (hfac : IsGaussPrimaryFactorization α (pre ++ [(π_g, e_g)])) :
    IsGaussGPF π_g α ∧ (let m_pre := gaussPrimaryPart (gaussSigProd pre); IsGaussPrimaryFactorization m_pre pre ∧ (∃ u : GaussInt, gaussNormSq u = 1 ∧ α = u * m_pre * π_g ^ e_g) ∧ (pre ≠ [] → ∀ π_pre, IsGaussGPF π_pre m_pre → gaussLexLT π_pre π_g)) := by
  have hgpf := isGaussGPF_of_factorization_last hfac; obtain ⟨hpw, hspec, u, hu, hα⟩ := hfac
  have hdec := gaussPrimaryDecompose (gaussSigProd_ne_zero pre fun pe hpe => hspec pe (List.mem_append_left _ hpe)); set m_pre := gaussPrimaryPart (gaussSigProd pre)
  have hconj_ns : gaussNormSq (gaussConj (gaussPrimaryUnit (gaussSigProd pre))) = 1 := by unfold gaussNormSq gaussConj; simpa [gaussNormSq] using hdec.1
  have hfac_pre : IsGaussPrimaryFactorization m_pre pre := ⟨(pairwise_append_last pre (π_g, e_g) hpw).1, fun pe hpe => hspec pe (List.mem_append_left _ hpe), ⟨gaussConj (gaussPrimaryUnit (gaussSigProd pre)), hconj_ns, rfl⟩⟩
  have hsp_app : gaussSigProd (pre ++ [(π_g, e_g)]) = gaussSigProd pre * π_g ^ e_g := by unfold gaussSigProd; simp only [List.map_append, List.prod_append, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  have hα_pre : α = (u * gaussPrimaryUnit (gaussSigProd pre)) * m_pre * π_g ^ e_g := by rw [hα, hsp_app]; (conv_lhs => rw [← hdec.2.2]); ring
  refine ⟨hgpf, hfac_pre, ⟨u * gaussPrimaryUnit (gaussSigProd pre), by rw [gaussNormSq_mul, hu, hdec.1, mul_one], hα_pre⟩, fun hne π_pre hpre_gpf => ?_⟩
  obtain ⟨pre', x', heq⟩ := list_eq_append_last pre hne; rw [heq] at hfac_pre; obtain rfl : π_pre = x'.1 := isGaussGPF_unique hpre_gpf (isGaussGPF_of_factorization_last hfac_pre)
  exact (pairwise_append_last pre (π_g, e_g) hpw).2 x' (heq ▸ List.mem_append_right pre' List.mem_cons_self)
/-- **`IG-GPF-2` (`Ω = 2` vs `Ω ≥ 3` LPF/GPF Duality):** -/
theorem gauss_omega2_vs_omega3_lpf_gpf_duality {α : GaussInt} {fs : List (GaussInt × ℕ)} (hfac : IsGaussPrimaryFactorization α fs) (h1 : 1 ≤ gaussSmallOmegaOf fs) :
    (gaussSmallOmegaOf fs = 1 ↔ ∀ π_l π_g, IsGaussLPF π_l α → IsGaussGPF π_g α → π_l = π_g) ∧ (2 ≤ gaussSmallOmegaOf fs ↔ ∀ π_l π_g, IsGaussLPF π_l α → IsGaussGPF π_g α → gaussLexLT π_l π_g) ∧
    (gaussBigOmegaOf fs = 2 → (∃ π, fs = [(π, 2)] ∧ gaussNormSq α = gaussNormSq π ^ 2) ∨ (∃ π₁ π₂, gaussLexLT π₁ π₂ ∧ fs = [(π₁, 1), (π₂, 1)] ∧ gaussNormSq α = gaussNormSq π₁ * gaussNormSq π₂)) ∧
    (3 ≤ gaussBigOmegaOf fs → ∀ π_l π_g, IsGaussLPF π_l α → IsGaussGPF π_g α → gaussNormSq π_l ^ 2 * gaussNormSq π_g ≤ gaussNormSq α) := by
  have hne : fs ≠ [] := fun h0 => by unfold gaussSmallOmegaOf at h1; rw [h0] at h1; simp at h1
  obtain ⟨π_h, e_h, rest, rfl⟩ : ∃ π_h e_h rest, fs = (π_h, e_h) :: rest := match fs, hne with | (π_h, e_h) :: rest, _ => ⟨π_h, e_h, rest, rfl⟩
  obtain ⟨pre, ⟨π_t, e_t⟩, heq_app⟩ := list_eq_append_last ((π_h, e_h) :: rest) hne
  have hlpf_h := isGaussLPF_of_factorization_head hfac; have hgpf_t := isGaussGPF_of_factorization_last (heq_app ▸ hfac)
  have h_eq1 : gaussSmallOmegaOf ((π_h, e_h) :: rest) = 1 ↔ ∀ π_l π_g, IsGaussLPF π_l α → IsGaussGPF π_g α → π_l = π_g := by
    unfold gaussSmallOmegaOf; constructor
    · intro hsm π_l π_g hl hg; cases rest with
      | nil => cases pre with
        | nil => simp only [List.nil_append, List.cons.injEq, and_true] at heq_app; have hπ_eq : π_h = π_t := (Prod.mk.inj heq_app).1; rw [isGaussLPF_unique hl hlpf_h, isGaussGPF_unique hg hgpf_t, hπ_eq]
        | cons _ _ => exfalso; have hc := congrArg List.length heq_app; simp at hc
      | cons _ _ => simp at hsm
    · intro hall; by_contra hne1; cases rest with
      | nil => exact hne1 rfl
      | cons _ _ =>
        cases pre with
        | nil => have hc := congrArg List.length heq_app; simp only [List.nil_append, List.length_cons, List.length_nil] at hc; linarith
        | cons x xs =>
          have hx1 : π_h = x.1 := congrArg Prod.fst (by injection heq_app)
          have hlt : gaussLexLT π_h π_t := hx1 ▸ (pairwise_append_last (x :: xs) (π_t, e_t) (heq_app ▸ hfac.1)).2 x List.mem_cons_self; rw [hall π_h π_t hlpf_h hgpf_t] at hlt; exact gaussLexLT_irrefl _ hlt
  refine ⟨h_eq1, ⟨fun h2 π_l π_g hl hg => (gaussLPF_le_gaussGPF hl hg).elim id fun heq => False.elim (by have := h_eq1.mpr (fun p1 p2 hp1 hp2 => by rw [isGaussLPF_unique hp1 hl, isGaussGPF_unique hp2 hg, heq]); linarith),
    fun hlt => by by_contra hlt2; exact gaussLexLT_irrefl π_h ((h_eq1.mp (by linarith) π_h π_t hlpf_h hgpf_t) ▸ hlt π_h π_t hlpf_h hgpf_t)⟩, ?_, ?_⟩
  · intro hΩ2; obtain ⟨hpw, hspec, u, hu, hα⟩ := hfac; rcases rest with _ | ⟨⟨π₂, e₂⟩, rest'⟩
    · have he2 : e_h = 2 := by unfold gaussBigOmegaOf at hΩ2; simp at hΩ2; exact hΩ2
      subst he2; exact Or.inl ⟨π_h, rfl, by rw [hα, gaussNormSq_mul, hu, one_mul]; unfold gaussSigProd; simp [pow_two, gaussNormSq_mul]⟩
    · have hr' : rest' = [] := by by_contra hne'; cases rest' with | nil => exact hne' rfl | cons x t => have h1x := (hspec x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))).2; have h1h := (hspec (π_h, e_h) List.mem_cons_self).2; have h12 := (hspec (π₂, e₂) (List.mem_cons_of_mem _ List.mem_cons_self)).2; dsimp only at h1x h1h h12; unfold gaussBigOmegaOf at hΩ2; simp at hΩ2; linarith [Nat.zero_le (List.map Prod.snd t).sum]
      subst hr'; have h1' := (hspec (π_h, e_h) List.mem_cons_self).2; have h2' := (hspec (π₂, e₂) (List.mem_cons_of_mem _ List.mem_cons_self)).2
      have he_h_eq : e_h = 1 := by unfold gaussBigOmegaOf at hΩ2; simp at hΩ2; linarith
      have he2_eq : e₂ = 1 := by unfold gaussBigOmegaOf at hΩ2; simp at hΩ2; linarith
      subst he_h_eq he2_eq; exact Or.inr ⟨π_h, π₂, (List.pairwise_cons.mp hpw).1 (π₂, 1) List.mem_cons_self, rfl, by rw [hα, gaussNormSq_mul, hu, one_mul]; unfold gaussSigProd; simp [gaussNormSq_mul]⟩
  · intro hΩ3 π_l π_g hl hg; rw [isGaussLPF_unique hl hlpf_h, isGaussGPF_unique hg hgpf_t]
    obtain ⟨_, _, ⟨u_pre, hu_pre, hα_pre⟩, _⟩ := gaussGPF_cofactor_and_shellPrecursor (heq_app ▸ hfac); obtain ⟨hpw, hspec, _, _, _⟩ := hfac
    have het1 : 1 ≤ e_t := (hspec (π_t, e_t) (heq_app ▸ List.mem_append_right pre List.mem_cons_self)).2
    have hΩ_split : gaussBigOmegaOf pre + e_t = gaussBigOmegaOf ((π_h, e_h) :: rest) := by have := congrArg gaussBigOmegaOf heq_app; rw [this]; unfold gaussBigOmegaOf; rw [List.map_append, List.sum_append]; simp
    have hpre_pow := gaussNormSq_sigProd_ge_pow pre fun pe hpe => by have hin : pe ∈ (π_h, e_h) :: rest := heq_app ▸ List.mem_append_left [(π_t, e_t)] hpe; obtain ⟨hpr, he1⟩ := hspec pe hin; exact (List.mem_cons.mp hin).elim (by rintro rfl; exact ⟨hpr, he1, le_rfl⟩) (fun hrest => ⟨hpr, he1, gaussLexLE_norm_le (Or.inl ((List.pairwise_cons.mp hpw).1 pe hrest))⟩)
    have hdec_pre := gaussPrimaryDecompose (gaussSigProd_ne_zero pre fun pe hpe => hspec pe (heq_app ▸ List.mem_append_left [(π_t, e_t)] hpe))
    have hns_pre : gaussNormSq (gaussPrimaryPart (gaussSigProd pre)) = gaussNormSq (gaussSigProd pre) := by have := congrArg gaussNormSq hdec_pre.2.2; rw [gaussNormSq_mul, hdec_pre.1, one_mul] at this; exact this
    have hα_ns : gaussNormSq α = gaussNormSq (gaussSigProd pre) * gaussNormSq π_t ^ e_t := by rw [hα_pre, gaussNormSq_mul, gaussNormSq_mul, hu_pre, one_mul, hns_pre, gaussNormSq_pow_local]
    have hpow_t := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (gaussNormSq_nonneg _) (gaussLexLE_norm_le (gaussLPF_le_gaussGPF hlpf_h hgpf_t)) (e_t - 1)) (gaussNormSq_nonneg π_t); rw [← pow_succ, Nat.sub_add_cancel het1] at hpow_t
    have htot := mul_le_mul hpre_pow hpow_t (mul_nonneg (pow_nonneg (gaussNormSq_nonneg _) _) (gaussNormSq_nonneg _)) (gaussNormSq_nonneg _); rw [← mul_assoc, ← pow_add, ← hα_ns] at htot
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith [hlpf_h.1.2.1]) (by linarith [Nat.sub_add_cancel het1, hΩ_split, hΩ3])) (gaussNormSq_nonneg π_t)).trans htot
def gaussIndexedRSC5Of (fs : List (GaussInt × ℕ)) : IndexedRSC5Tuple :=
  let k := (fs.map (fun pe => linExp pe.2)).sum; let j := (fs.map (fun pe => sqInd pe.2)).sum; let ell := (fs.map (fun pe => cbExp pe.2)).sum; let s := (fs.map (fun pe => sharedInd pe.2)).sum
  { k := k, j := j, j0 := j - s, ell := ell, c0 := ell - s, s := s, B := (fs.map (fun pe => sqExp pe.2)).sum }
def gaussExactSpeciesOf (fs : List (GaussInt × ℕ)) : ExactSpecies14 := classify5Tuple (gaussIndexedRSC5Of fs)
/-- **`IG-GPF-3` (Above-`√U` Eight-Species `k = 0` Extinction in `ℤ[i]`):** -/
theorem gaussAboveSqrt_k0_species_extinction {α π_g : GaussInt} {fs : List (GaussInt × ℕ)} {U : ℕ}
    (hfac : IsGaussPrimaryFactorization α fs) (hΩ2 : 2 ≤ gaussBigOmegaOf fs) (hU : (gaussNormSq α).toNat ≤ U) (hgpf : IsGaussGPF π_g α) (h_gt : isqrtExec U < (gaussNormSq π_g).toNat) :
    let sp := gaussExactSpeciesOf fs; sp = .P_B ∨ sp = .P_SQ ∨ sp = .P_C ∨ sp = .P_SQ_C := by
  have hne : fs ≠ [] := fun h0 => by unfold gaussBigOmegaOf at hΩ2; rw [h0] at hΩ2; simp at hΩ2
  obtain ⟨pre, ⟨π_t, e_t⟩, heq⟩ := list_eq_append_last fs hne; have hπ_eq : π_t = π_g := isGaussGPF_unique (isGaussGPF_of_factorization_last (heq ▸ hfac)) hgpf; subst π_t
  have he_t_ge1 : 1 ≤ e_t := (hfac.2.1 (π_g, e_t) (heq ▸ List.mem_append_right pre List.mem_cons_self)).2
  have hU_lt : U < (gaussNormSq π_g).toNat * (gaussNormSq π_g).toNat := lt_of_lt_of_le (isqrtExec_spec U).2 (Nat.mul_le_mul (Nat.succ_le_of_lt h_gt) (Nat.succ_le_of_lt h_gt))
  have hα_ne := gauss_factorization_ne_zero hfac
  have he_t_eq1 : e_t = 1 := by
    by_contra hne1; obtain ⟨_, _, u, hu, hα⟩ := hfac
    have hdvd : π_g ^ 2 ∣ α := (gaussUnit_dvd_iff hu hα (π_g ^ 2)).mpr (by rw [heq]; unfold gaussSigProd; rw [List.map_append, List.prod_append]; simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]; exact dvd_mul_of_dvd_right (pow_dvd_pow π_g (Nat.succ_le_of_lt (lt_of_le_of_ne he_t_ge1 (Ne.symm hne1)))) _)
    have hle := gaussNormSq_le_of_dvd hα_ne hdvd; rw [pow_two, gaussNormSq_mul] at hle
    have hnat : (gaussNormSq π_g).toNat * (gaussNormSq π_g).toNat ≤ (gaussNormSq α).toNat := by rw [← Int.ofNat_le, Nat.cast_mul, Int.toNat_of_nonneg (by linarith [hgpf.1.2.1]), Int.toNat_of_nonneg (gaussNormSq_nonneg α)]; exact hle
    linarith
  set I := gaussIndexedRSC5Of fs
  have hk_pos : 1 ≤ I.k := by
    have hle_sum : ∀ (x : ℕ) (l : List ℕ), x ∈ l → x ≤ l.sum := fun x l hx => by induction l with | nil => simp at hx | cons a as ihl => exact (List.mem_cons.mp hx).elim (· ▸ Nat.le_add_right _ _) (fun h => (ihl h).trans (Nat.le_add_left _ _))
    exact hle_sum 1 _ (List.mem_map.mpr ⟨(π_g, 1), he_t_eq1 ▸ heq ▸ List.mem_append_right pre List.mem_cons_self, by norm_num [linExp, cbExp, Topologies.Domains.NaturalNumbers.natMin_eq_min]⟩)
  have hk_f : (I.k == 0) = false := beq_eq_false_iff_ne.mpr (by linarith)
  have hsum_cons : ∀ l : List (GaussInt × ℕ), (l.map (fun pe => linExp pe.2)).sum + 2 * (l.map (fun pe => sqExp pe.2)).sum + 3 * (l.map (fun pe => cbExp pe.2)).sum = gaussBigOmegaOf l := fun l => by
    induction l with | nil => simp [gaussBigOmegaOf] | cons pe rest ihl => have := (ExactSpecies.PrimeEX.PrimeExDefinitions.local_primeEx_reconstruct_and_exclusivity pe.2).1; unfold gaussBigOmegaOf at ihl ⊢; simp only [List.map_cons, List.sum_cons] at ihl ⊢; linarith
  have hB_eq0 : I.j = 0 → I.B = 0 := fun hj => by
    suffices h : ∀ l : List (GaussInt × ℕ), (l.map (fun pe => sqInd pe.2)).sum = 0 → (l.map (fun pe => sqExp pe.2)).sum = 0 from h fs hj
    intro l hl; induction l with | nil => simp | cons pe rest ihl => simp only [List.map_cons, List.sum_cons, Nat.add_eq_zero_iff] at hl ⊢; exact ⟨by by_contra hne; have hs := hl.1; unfold sqInd at hs; rw [Topologies.Domains.NaturalNumbers.natMin_eq_min, min_eq_left (Nat.pos_of_ne_zero hne)] at hs; norm_num at hs, ihl hl.2⟩
  change (let sp := classify5Tuple I; sp = .P_B ∨ sp = .P_SQ ∨ sp = .P_C ∨ sp = .P_SQ_C)
  dsimp only; unfold classify5Tuple; rw [hk_f]; simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  cases hj : I.j == 0 <;> cases hl : I.ell == 0
  · by_cases hj0 : I.j0 = 0 <;> simp [hj0]
  · cases hj0 : I.j0 == 0 <;> simp
  · by_cases hj0 : I.j0 = 0 <;> simp [hj0]
  · cases hk1 : I.k == 1
    · simp
    · exfalso; have hom := hsum_cons fs; change I.k + 2 * I.B + 3 * I.ell = gaussBigOmegaOf fs at hom; rw [beq_iff_eq.mp hk1, hB_eq0 (beq_iff_eq.mp hj), beq_iff_eq.mp hl] at hom; linarith
/-- `B`-smooth vs `B`-rough partition by Gaussian GPF norm bound (`IG-GPF`). -/
theorem gaussBSmooth_bRough_partition (S : Finset GaussInt) (B : ℤ) (hS : ∀ α ∈ S, 2 ≤ gaussNormSq α) :
    S.card = (S.filter (fun α => ∃ π, IsGaussGPF π α ∧ gaussNormSq π ≤ B)).card + (S.filter (fun α => ∃ π, IsGaussGPF π α ∧ B < gaussNormSq π)).card := by
  have hdisj : Disjoint (S.filter (fun α => ∃ π, IsGaussGPF π α ∧ gaussNormSq π ≤ B)) (S.filter (fun α => ∃ π, IsGaussGPF π α ∧ B < gaussNormSq π)) :=
    Finset.disjoint_filter.mpr fun _ _ ⟨π₁, h1, hle⟩ ⟨π₂, h2, hgt⟩ => by rw [isGaussGPF_unique h1 h2] at hle; linarith
  have huni : (S.filter (fun α => ∃ π, IsGaussGPF π α ∧ gaussNormSq π ≤ B)) ∪ (S.filter (fun α => ∃ π, IsGaussGPF π α ∧ B < gaussNormSq π)) = S := by
    ext α; simp only [Finset.mem_union, Finset.mem_filter]; refine ⟨fun h => h.elim (·.1) (·.1), fun hα => ?_⟩
    obtain ⟨π, hπ⟩ := exists_isGaussGPF (hS α hα); exact (le_or_gt (gaussNormSq π) B).elim (fun h => Or.inl ⟨hα, π, hπ, h⟩) (fun h => Or.inr ⟨hα, π, hπ, h⟩)
  rw [← Finset.card_union_of_disjoint hdisj, huni]
/-- Unique norm-2 primary Gaussian prime `1 + i`; every other primary Gaussian prime has norm `≥ 5` (`IG-GPF-4`). -/
theorem gaussPrimaryPrime_normSq_two_or_ge_five {π : GaussInt} (hπ : isGaussPrimaryPrime π) : π = ⟨1, 1⟩ ∨ 5 ≤ gaussNormSq π := by
  refine (lt_or_ge (gaussNormSq π) 5).elim (fun hlt => Or.inl ?_) Or.inr
  have hre1 : 1 ≤ π.re := Int.add_one_le_of_lt hπ.1.1; have him0 : 0 ≤ π.im := hπ.1.2; have hre_le2 : π.re ≤ 2 := by unfold gaussNormSq at hlt; nlinarith [mul_self_nonneg π.im]
  rcases le_or_gt π.re 1 with hr1 | hr2
  · have hre_eq : π.re = 1 := le_antisymm hr1 hre1
    refine (le_or_gt π.im 0).elim (fun hi0 => False.elim (by
      have hns1 : gaussNormSq π = 1 := by unfold gaussNormSq; rw [hre_eq, le_antisymm hi0 him0]; norm_num
      linarith [hπ.2.1])) fun hi1 => ?_
    have hi1' : 1 ≤ π.im := Int.add_one_le_of_lt hi1
    exact (le_or_gt π.im 1).elim (fun hi_le1 => by ext <;> [exact hre_eq; exact le_antisymm hi_le1 hi1']) fun _ => False.elim (by unfold gaussNormSq at hlt; nlinarith)
  · have hre_eq : π.re = 2 := le_antisymm hre_le2 (Int.add_one_le_of_lt hr2); exfalso
    rcases eq_or_lt_of_le him0 with him0' | him_pos
    · have hπ20 : π = ⟨2, 0⟩ := by ext <;> [exact hre_eq; exact him0'.symm]
      have him1 := congrArg GaussInt.im (hπ.2.2 ⟨1, 1⟩ ⟨by norm_num, by norm_num⟩ (by unfold gaussNormSq; norm_num) ⟨⟨1, -1⟩, by rw [hπ20]; ext <;> norm_num⟩); rw [hπ20] at him1; norm_num at him1
    · have hi1' : 1 ≤ π.im := Int.add_one_le_of_lt him_pos; unfold gaussNormSq at hlt; nlinarith
/-- **`IG-GPF-5` (2D Stage Semiprime Creation Count `n + 1` at `gpf = π_n`):** -/
theorem gaussStageSemiprime_count_eq (π_n : GaussInt) (hπ : isGaussPrimaryPrime π_n) (P_pref : Finset GaussInt) (h_pref : ∀ q ∈ P_pref, isGaussPrimaryPrime q ∧ gaussLexLT q π_n) :
    let mixed := P_pref.image (fun q => q * π_n); let allOmega2 := insert (π_n * π_n) mixed
    mixed.card = P_pref.card ∧ π_n * π_n ∉ mixed ∧ allOmega2.card = P_pref.card + 1 ∧
    (∀ q ∈ P_pref, IsGaussPrimaryFactorization (q * π_n) [(q, 1), (π_n, 1)] ∧ IsGaussGPF π_n (q * π_n)) ∧ (IsGaussPrimaryFactorization (π_n * π_n) [(π_n, 2)] ∧ IsGaussGPF π_n (π_n * π_n)) := by
  have hπ_ne : π_n ≠ 0 := (gaussNormSq_pos_iff π_n).mp (by linarith [hπ.2.1])
  have hinj : Function.Injective (fun q => q * π_n) := fun _ _ h => by dsimp only at h; exact sub_eq_zero.mp ((eq_zero_or_eq_zero_of_mul_eq_zero (by rw [sub_mul, h, sub_self])).resolve_right hπ_ne)
  have hfac_mix : ∀ q ∈ P_pref, IsGaussPrimaryFactorization (q * π_n) [(q, 1), (π_n, 1)] := fun q hq =>
    ⟨List.pairwise_cons.mpr ⟨fun pe hpe => by rw [List.mem_singleton.mp hpe]; exact (h_pref q hq).2, List.pairwise_cons.mpr ⟨fun _ hm => by simp at hm, List.Pairwise.nil⟩⟩,
      fun pe hpe => (List.mem_cons.mp hpe).elim (· ▸ ⟨(h_pref q hq).1, le_rfl⟩) (fun h1 => by rw [List.mem_singleton.mp h1]; exact ⟨hπ, le_rfl⟩), ⟨1, by simp [gaussNormSq], by unfold gaussSigProd; simp⟩⟩
  have hfac_sq : IsGaussPrimaryFactorization (π_n * π_n) [(π_n, 2)] := ⟨List.pairwise_cons.mpr ⟨fun _ hm => by simp at hm, List.Pairwise.nil⟩, fun pe hpe => by rw [List.mem_singleton.mp hpe]; exact ⟨hπ, by norm_num⟩, ⟨1, by simp [gaussNormSq], by unfold gaussSigProd; simp [pow_two]⟩⟩
  have hnot_mem : π_n * π_n ∉ P_pref.image (fun q => q * π_n) := fun hm => by obtain ⟨q, hq, hqq⟩ := Finset.mem_image.mp hm; exact gaussLexLT_irrefl π_n ((hinj hqq) ▸ (h_pref q hq).2)
  refine ⟨Finset.card_image_of_injective P_pref hinj, hnot_mem, (Finset.card_insert_of_notMem hnot_mem).trans (congrArg (· + 1) (Finset.card_image_of_injective P_pref hinj)),
    fun q hq => ⟨hfac_mix q hq, isGaussGPF_of_factorization_last (pre := [(q, 1)]) (e_g := 1) (hfac_mix q hq)⟩, ⟨hfac_sq, isGaussGPF_of_factorization_last (pre := []) (e_g := 2) hfac_sq⟩⟩
/-- Bridge to rational `LimitsAndBounds.GPFownershipRules` (`#067`). -/
theorem gpfOwnershipRules_rational_bridge {n E q0 q1 q2 p_n q : ℕ} (hc : LimitsAndBounds.CompositeKnowledgeRules.IsProperComposite n) (hnE : n ≤ E)
    (h_gt : isqrtExec E < LimitsAndBounds.GPFownershipRules.gpfOf n) (hq : 2 ≤ q0 ∧ q0 < q1 ∧ q1 < q2) (h_elig : ∀ p ∈ ExactSpecies.PrimeEX.DehydratingPrimeEx.primeSupportFinset n, p = q0 ∨ p = q1 ∨ q2 ≤ p)
    (hpn : Nat.Prime p_n) (hq_next : PrimePulseGenerator.FactorialPrimorialGeneratorSource.IsNextPrimeAboveCutoff p_n q) :
    (let sp := ExactSpecies.ExactSpecies_canonicalDefinitions.exactSpeciesOf n; sp = .P_B ∨ sp = .P_SQ ∨ sp = .P_C ∨ sp = .P_SQ_C) ∧
    LimitsAndBounds.GPFownershipRules.speciesMinBirth (ExactSpecies.ExactSpecies_canonicalDefinitions.exactSpeciesOf n) q0 q1 q2 ≤ n ∧
    LimitsAndBounds.GPFownershipRules.gpfOf n ≤ LimitsAndBounds.GPFownershipRules.speciesGPFMaxBound (ExactSpecies.ExactSpecies_canonicalDefinitions.exactSpeciesOf n) q0 q1 q2 E ∧
    ((Finset.Icc 2 (q * q)).filter (fun m => Topologies.Domains.ExactExponentDomains_PrimeEx.bigOmega m = 2 ∧ LimitsAndBounds.GPFownershipRules.gpfOf m = q)).card = ((Finset.Icc 2 p_n).filter Nat.Prime).card + 1 :=
  ⟨LimitsAndBounds.GPFownershipRules.above_sqrt_eight_k_zero_species_extinction hc hnE h_gt, (LimitsAndBounds.GPFownershipRules.speciesGPFMaxBound_sound hq hc.1 hnE h_elig).1,
    (LimitsAndBounds.GPFownershipRules.speciesGPFMaxBound_sound hq hc.1 hnE h_elig).2, (LimitsAndBounds.GPFownershipRules.gpf_stage_semiprime_creation_count hpn hq_next).2.2.2⟩

-- SECTION 3: `IG-PSEUDO-1..5` (2D PSEUDO-GPF, HISTORY SURPLUS & PSEUDOPRIME)
def gaussPseudoSpeciesOf (fs : List (GaussInt × ℕ)) : PseudoSpecies9 := presenceCoarse9Of (gaussIndexedRSC5Of fs)
noncomputable def gaussJointOwnerShell (S : Finset GaussInt) (π_r π_g : GaussInt) : Finset GaussInt := S.filter (fun α => IsGaussLPF π_r α ∧ IsGaussGPF π_g α)
def gaussHistoryMultiplicity (fs : List (GaussInt × ℕ)) : ℕ := (fs.map (fun pe => LimitsAndBounds.PseudoGPFownershipRules.localHistoryCount pe.2)).prod
def gaussHistorySurplus (fs : List (GaussInt × ℕ)) : ℕ := gaussHistoryMultiplicity fs - 1
def gaussAltHistoryMinOnset (π_r π_g π_p : GaussInt) : ℕ :=
  let rn := (gaussNormSq π_r).toNat; let gn := (gaussNormSq π_g).toNat; let pn := (gaussNormSq π_p).toNat
  if π_r = π_g then rn ^ 4 else if π_p = π_r then rn ^ 4 * gn else if π_p = π_g then rn * gn ^ 4 else rn * pn ^ 4 * gn
noncomputable def gaussProperPrimeSupport (J : Finset GaussInt) (x : GaussInt) : Finset GaussInt := J.filter (fun π => isGaussPrimaryPrime π ∧ π ∣ x ∧ gaussNormSq π < gaussNormSq x)
noncomputable def gaussPairProperSupport (M R : GaussInt) (J : Finset GaussInt) : Finset GaussInt := gaussProperPrimeSupport J (M - R) ∪ gaussProperPrimeSupport J (M + R)
/-- **`IG-PSEUDO-1` (`PS_SQ` Even-Depth Lock in `ℤ[i]`):** -/
theorem gauss_ps_sq_even_depth_lock {fs : List (GaussInt × ℕ)} (hpos : ∀ pe ∈ fs, 1 ≤ pe.2) (hpsq : gaussPseudoSpeciesOf fs = .PS_SQ) : ∀ pe ∈ fs, 2 ≤ pe.2 ∧ pe.2 % 2 = 0 := by
  set I := gaussIndexedRSC5Of fs
  have hk_ell : I.k = 0 ∧ I.ell = 0 := by
    change presenceCoarse9Of I = .PS_SQ at hpsq; unfold presenceCoarse9Of at hpsq
    cases hk : I.k == 0 <;> cases hj : I.j == 0 <;> cases hl : I.ell == 0 <;> simp [hk, hj, hl] at hpsq
    · cases h1 : (I.k == 1) <;> simp_all
    · exact ⟨beq_iff_eq.mp hk, beq_iff_eq.mp hl⟩
  have hzero : ∀ (f : ℕ → ℕ) (l : List (GaussInt × ℕ)), (l.map (fun pe => f pe.2)).sum = 0 → ∀ pe ∈ l, f pe.2 = 0 := fun f l hsum pe hpe => by
    induction l with | nil => simp at hpe | cons x xs ih => simp only [List.map_cons, List.sum_cons, Nat.add_eq_zero_iff] at hsum; exact (List.mem_cons.mp hpe).elim (· ▸ hsum.1) (ih hsum.2)
  intro pe hpe; have he1 := hpos pe hpe; have hlin0 := hzero linExp fs hk_ell.1 pe hpe; have hcb0 := hzero cbExp fs hk_ell.2 pe hpe
  have hev : pe.2 % 2 = 0 := (Nat.mod_two_eq_zero_or_one pe.2).elim id fun hm1 => False.elim <|
    (eq_or_lt_of_le he1).elim (fun heq1 => by rw [← heq1] at hlin0; norm_num [linExp, cbExp, Topologies.Domains.NaturalNumbers.natMin_eq_min] at hlin0) fun hgt1 => by
      have hcb1 : cbExp pe.2 = 1 := by unfold cbExp; rw [Topologies.Domains.NaturalNumbers.natMin_eq_min, hm1]; exact min_eq_left ((Nat.le_div_iff_mul_le (by norm_num)).mpr (by linarith))
      linarith
  exact ⟨(eq_or_lt_of_le he1).elim (fun heq1 => False.elim (by rw [← heq1] at hev; norm_num at hev)) Nat.succ_le_of_lt, hev⟩
/-- **`IG-PSEUDO-2` (Disjoint Joint `(π_r, π_g)` Owner Shells Partition):** -/
theorem gaussJointOwnerShell_partition (S P_S : Finset GaussInt) (hP_cov : ∀ α ∈ S, ∃ π_r ∈ P_S, ∃ π_g ∈ P_S, IsGaussLPF π_r α ∧ IsGaussGPF π_g α) :
    S.card = ∑ π_r ∈ P_S, ∑ π_g ∈ P_S.filter (gaussLexLE π_r ·), (gaussJointOwnerShell S π_r π_g).card := by
  have hdisj_r : (P_S : Set GaussInt).PairwiseDisjoint (fun π_r => S.filter (fun α => IsGaussLPF π_r α)) := fun _ _ _ _ hne => Finset.disjoint_filter.mpr fun _ _ h1 h2 => hne (isGaussLPF_unique h1 h2)
  have huni_r : P_S.biUnion (fun π_r => S.filter (fun α => IsGaussLPF π_r α)) = S := by ext α; simp only [Finset.mem_biUnion, Finset.mem_filter]; exact ⟨fun ⟨_, _, hα, _⟩ => hα, fun hα => by obtain ⟨π_r, hr, _, _, hl, _⟩ := hP_cov α hα; exact ⟨π_r, hr, hα, hl⟩⟩
  conv_lhs => rw [← huni_r, Finset.card_biUnion hdisj_r]
  refine Finset.sum_congr rfl fun π_r _ => ?_; set F_r := S.filter (fun α => IsGaussLPF π_r α); set P_g := P_S.filter (gaussLexLE π_r ·)
  have hdisj_g : (P_g : Set GaussInt).PairwiseDisjoint (fun π_g => F_r.filter (fun α => IsGaussGPF π_g α)) := fun _ _ _ _ hne => Finset.disjoint_filter.mpr fun _ _ h1 h2 => hne (isGaussGPF_unique h1 h2)
  have huni_g : P_g.biUnion (fun π_g => F_r.filter (fun α => IsGaussGPF π_g α)) = F_r := by
    ext α; simp only [F_r, P_g, Finset.mem_biUnion, Finset.mem_filter]; refine ⟨fun ⟨_, _, ⟨hα, hl⟩, _⟩ => ⟨hα, hl⟩, fun ⟨hα, hl⟩ => ?_⟩
    obtain ⟨π_r', _, π_g, hg_mem, hl', hg'⟩ := hP_cov α hα; obtain rfl : π_r' = π_r := isGaussLPF_unique hl' hl; exact ⟨π_g, ⟨hg_mem, gaussLPF_le_gaussGPF hl hg'⟩, ⟨hα, hl⟩, hg'⟩
  conv_lhs => rw [← huni_g, Finset.card_biUnion hdisj_g]
  refine Finset.sum_congr rfl fun π_g _ => ?_; congr 1; ext α; simp [F_r, gaussJointOwnerShell, and_assoc]
private lemma gaussCoprimePowDvd {q₁ q₂ α : GaussInt} (hq1 : isGaussPrimaryPrime q₁) (hq2 : isGaussPrimaryPrime q₂) (hne : q₁ ≠ q₂) (k₁ k₂ : ℕ) (hd1 : q₁ ^ k₁ ∣ α) (hd2 : q₂ ^ k₂ ∣ α) : q₁ ^ k₁ * q₂ ^ k₂ ∣ α := by
  rcases hd1 with ⟨c, hc⟩; suffices h : ∀ (m : ℕ) (c₀ : GaussInt), q₂ ^ m ∣ q₁ ^ k₁ * c₀ → q₂ ^ m ∣ c₀ by obtain ⟨d, hd⟩ := h k₂ c (hc ▸ hd2); exact ⟨d, by rw [hc, hd]; ring⟩
  intro m; induction m with | zero => intro _ _; simp | succ m ih =>
    intro c₀ hd; rw [pow_succ'] at hd ⊢; have hq2_c : q₂ ∣ c₀ := (isGaussPrimaryPrime_dvd_mul hq2 (dvd_trans ⟨q₂ ^ m, by ring⟩ hd)).resolve_left (fun hk1 => hne (hq1.2.2 q₂ hq2.1 hq2.2.1 (isGaussPrimaryPrime_dvd_pow hq2 k₁ hk1)).symm)
    rcases hq2_c with ⟨c₁, rfl⟩; obtain ⟨t, ht⟩ := hd
    obtain ⟨d, hd'⟩ := ih c₁ ⟨t, gauss_mul_left_cancel ((gaussNormSq_pos_iff q₂).mp (by linarith [hq2.2.1])) (by rw [mul_left_comm, ht, mul_assoc])⟩; exact ⟨d, by rw [hd']; ring⟩
/-- **`IG-PSEUDO-3` (Exact `e ∈ {1,2,3,5}` History Surplus Characterization & Onset):** -/
theorem gaussHistorySurplus_zero_iff_and_altOnset {α π_r π_g : GaussInt} {fs : List (GaussInt × ℕ)} (hfac : IsGaussPrimaryFactorization α fs) (hlpf : IsGaussLPF π_r α) (hgpf : IsGaussGPF π_g α) :
    gaussHistorySurplus fs.reverse = gaussHistorySurplus fs ∧ (gaussHistorySurplus fs = 0 ↔ ∀ pe ∈ fs, sqExp pe.2 ≤ 1 ∧ pe.2 ≠ 4 ∧ pe.2 ≤ 5) ∧
    (1 ≤ gaussHistorySurplus fs → ∃ pe ∈ fs, (pe.2 = 4 ∨ 6 ≤ pe.2) ∧ gaussAltHistoryMinOnset π_r π_g pe.1 ≤ (gaussNormSq α).toNat ∧
      LimitsAndBounds.PseudoGPFownershipRules.altHistoryMinOnset (gaussNormSq π_r).toNat (gaussNormSq π_g).toNat (gaussNormSq pe.1).toNat ≤ gaussAltHistoryMinOnset π_r π_g pe.1) := by
  have hrev : gaussHistoryMultiplicity fs.reverse = gaussHistoryMultiplicity fs := by unfold gaussHistoryMultiplicity; rw [List.map_reverse, List.prod_reverse]
  have hlist_ge1 : ∀ l : List (GaussInt × ℕ), 1 ≤ (l.map (fun pe => LimitsAndBounds.PseudoGPFownershipRules.localHistoryCount pe.2)).prod := fun l => by induction l with | nil => simp | cons x xs ih => simp only [List.map_cons, List.prod_cons]; exact Nat.mul_pos (LimitsAndBounds.PrimorialLittleOmegaAndLPFGPFHistoryBounds.one_le_partExec_and_eq_one_iff (sqExp x.2)).1 ih
  have hprod_eq1 : ∀ l : List (GaussInt × ℕ), (l.map (fun pe => LimitsAndBounds.PseudoGPFownershipRules.localHistoryCount pe.2)).prod = 1 ↔ ∀ pe ∈ l, LimitsAndBounds.PseudoGPFownershipRules.localHistoryCount pe.2 = 1 := fun l => by induction l with | nil => simp | cons x xs ih => simp only [List.map_cons, List.prod_cons, mul_eq_one]; exact ⟨fun ⟨h1, h2⟩ pe hp => (List.mem_cons.mp hp).elim (· ▸ h1) ((ih.mp h2) pe), fun hall => ⟨hall x List.mem_cons_self, ih.mpr fun pe hp => hall pe (List.mem_cons_of_mem x hp)⟩⟩
  have hiff : gaussHistorySurplus fs = 0 ↔ ∀ pe ∈ fs, sqExp pe.2 ≤ 1 ∧ pe.2 ≠ 4 ∧ pe.2 ≤ 5 := by
    unfold gaussHistorySurplus; have h1_ge : 1 ≤ gaussHistoryMultiplicity fs := hlist_ge1 fs
    have hz_eq : gaussHistoryMultiplicity fs - 1 = 0 ↔ gaussHistoryMultiplicity fs = 1 := ⟨fun h => Nat.le_antisymm (by have hs := Nat.sub_add_cancel h1_ge; linarith) h1_ge, fun h => by rw [h]⟩
    rw [hz_eq]; unfold gaussHistoryMultiplicity; rw [hprod_eq1 fs]; refine ⟨fun hall pe hpe => ?_, fun hall pe hpe => (LimitsAndBounds.PrimorialLittleOmegaAndLPFGPFHistoryBounds.one_le_partExec_and_eq_one_iff (sqExp pe.2)).2.mpr (hall pe hpe).1⟩
    have h1 := (LimitsAndBounds.PrimorialLittleOmegaAndLPFGPFHistoryBounds.one_le_partExec_and_eq_one_iff (sqExp pe.2)).2.mp (hall pe hpe); exact ⟨h1, (LimitsAndBounds.PrimorialLittleOmegaAndLPFGPFHistoryBounds.sqExp_le_one_iff_no_alt_history pe.2).mp h1⟩
  refine ⟨by unfold gaussHistorySurplus; rw [hrev], hiff, fun hpos => ?_⟩
  obtain ⟨⟨π_p, e_p⟩, hmem_p, hnot_p⟩ : ∃ pe ∈ fs, ¬ (sqExp pe.2 ≤ 1 ∧ pe.2 ≠ 4 ∧ pe.2 ≤ 5) := by by_contra hno; exact absurd (hiff.mpr fun pe hpe => by by_contra hbad; exact hno ⟨pe, hpe, hbad⟩) (by linarith)
  have he_case : e_p = 4 ∨ 6 ≤ e_p := by by_contra hno; have hle1 : sqExp e_p ≤ 1 := (LimitsAndBounds.PrimorialLittleOmegaAndLPFGPFHistoryBounds.sqExp_le_one_iff_no_alt_history e_p).mpr ⟨fun h => hno (Or.inl h), by by_contra hgt; exact hno (Or.inr (Nat.succ_le_of_lt (Nat.lt_of_not_ge hgt)))⟩; exact hnot_p ⟨hle1, (LimitsAndBounds.PrimorialLittleOmegaAndLPFGPFHistoryBounds.sqExp_le_one_iff_no_alt_history e_p).mp hle1⟩
  have he4 : 4 ≤ e_p := by rcases he_case with h4 | h6 <;> linarith
  have hα_ne := gauss_factorization_ne_zero hfac; obtain ⟨_, hspec, u, hu, hα⟩ := hfac; have hp_pr := (hspec _ hmem_p).1
  have hp_dvd4 : π_p ^ 4 ∣ α := (gaussUnit_dvd_iff hu hα (π_p ^ 4)).mpr (by clear * - hmem_p he4; induction fs with | nil => simp at hmem_p | cons x xs ih => unfold gaussSigProd; rw [List.map_cons, List.prod_cons]; exact (List.mem_cons.mp hmem_p).elim (fun hx => dvd_mul_of_dvd_left (hx ▸ pow_dvd_pow π_p he4) _) (fun hm => dvd_mul_of_dvd_right (ih hm) _))
  have hpow_le_α : ∀ z : GaussInt, z ∣ α → (gaussNormSq z).toNat ≤ (gaussNormSq α).toNat := fun z hz => by rw [← Int.ofNat_le, Int.toNat_of_nonneg (gaussNormSq_nonneg _), Int.toNat_of_nonneg (gaussNormSq_nonneg _)]; exact gaussNormSq_le_of_dvd hα_ne hz
  have hpow_nat : ∀ (z : GaussInt) (k : ℕ), (gaussNormSq (z ^ k)).toNat = (gaussNormSq z).toNat ^ k := fun z k => by rw [gaussNormSq_pow_local]; clear * -; induction k with | zero => simp | succ m ih => rw [pow_succ, Int.toNat_mul (pow_nonneg (gaussNormSq_nonneg _) _) (gaussNormSq_nonneg _), ih, pow_succ]
  refine ⟨(π_p, e_p), hmem_p, he_case, ?_, ?_⟩
  · unfold gaussAltHistoryMinOnset; by_cases hrg : π_r = π_g
    · subst hrg; rw [ite_eq_left rfl]; have hpeq := gaussLexLE_antisymm (hgpf.2.2 π_p hp_pr (dvd_trans ⟨π_p ^ 3, by ring⟩ hp_dvd4)) (hlpf.2.2 π_p hp_pr (dvd_trans ⟨π_p ^ 3, by ring⟩ hp_dvd4)); simpa [hpow_nat, hpeq] using hpow_le_α (π_p ^ 4) hp_dvd4
    · rw [ite_eq_right hrg]; by_cases hpr : π_p = π_r
      · subst hpr; rw [ite_eq_left rfl]; simpa [gaussNormSq_toNat_mul, hpow_nat] using hpow_le_α _ (gaussCoprimePowDvd hp_pr hgpf.1 hrg 4 1 hp_dvd4 ((pow_one π_g).symm ▸ hgpf.2.1))
      · rw [ite_eq_right hpr]; by_cases hpg : π_p = π_g
        · subst hpg; rw [ite_eq_left rfl]; simpa [gaussNormSq_toNat_mul, hpow_nat] using hpow_le_α _ (gaussCoprimePowDvd hlpf.1 hgpf.1 hrg 1 4 ((pow_one π_r).symm ▸ hlpf.2.1) hp_dvd4)
        · rw [ite_eq_right hpg]; obtain ⟨c, hc⟩ := gaussCoprimePowDvd hlpf.1 hp_pr (Ne.symm hpr) 1 4 ((pow_one π_r).symm ▸ hlpf.2.1) hp_dvd4
          have hgc : π_g ∣ c := (isGaussPrimaryPrime_dvd_mul hgpf.1 (hc ▸ hgpf.2.1)).resolve_left fun h12 => (isGaussPrimaryPrime_dvd_mul hgpf.1 h12).elim (fun hr => hrg (hlpf.1.2.2 π_g hgpf.1.1 hgpf.1.2.1 (by simpa using hr)).symm) (fun hp4 => hpg (hp_pr.2.2 π_g hgpf.1.1 hgpf.1.2.1 (isGaussPrimaryPrime_dvd_pow hgpf.1 4 hp4)).symm)
          rcases hgc with ⟨d, hd⟩; have hres := hpow_le_α (π_r ^ 1 * π_p ^ 4 * π_g ^ 1) ⟨d, by rw [hc, hd]; ring⟩
          simp only [gaussNormSq_toNat_mul, hpow_nat, pow_one] at hres; exact hres
  · unfold LimitsAndBounds.PseudoGPFownershipRules.altHistoryMinOnset gaussAltHistoryMinOnset; dsimp only
    set rn := (gaussNormSq π_r).toNat; set gn := (gaussNormSq π_g).toNat; set pn := (gaussNormSq π_p).toNat
    have hrn_le_gn : rn ≤ gn := by have h := gaussLexLE_norm_le (gaussLPF_le_gaussGPF hlpf hgpf); rwa [← Int.ofNat_le, Int.toNat_of_nonneg (gaussNormSq_nonneg _), Int.toNat_of_nonneg (gaussNormSq_nonneg _)]
    have hrn_le_pn : rn ≤ pn := by have h := gaussLexLE_norm_le (hlpf.2.2 π_p hp_pr (dvd_trans ⟨π_p ^ 3, by ring⟩ hp_dvd4)); rwa [← Int.ofNat_le, Int.toNat_of_nonneg (gaussNormSq_nonneg _), Int.toNat_of_nonneg (gaussNormSq_nonneg _)]
    have hpn_le_gn : pn ≤ gn := by have h := gaussLexLE_norm_le (hgpf.2.2 π_p hp_pr (dvd_trans ⟨π_p ^ 3, by ring⟩ hp_dvd4)); rwa [← Int.ofNat_le, Int.toNat_of_nonneg (gaussNormSq_nonneg _), Int.toNat_of_nonneg (gaussNormSq_nonneg _)]
    have hrn2 : 2 ≤ rn := by rw [← Int.ofNat_le, Int.toNat_of_nonneg (gaussNormSq_nonneg _)]; exact hlpf.1.2.1
    by_cases hrg : π_r = π_g
    · have hrng : rn = gn := by simp [rn, gn, hrg]
      simp only [hrg, ite_true, hrng, beq_self_eq_true, le_rfl]
    · rw [ite_eq_right hrg]; by_cases hrng : rn = gn
      · simp only [hrng, beq_self_eq_true, ite_true]
        have hpn_eq : pn = gn := le_antisymm hpn_le_gn (hrng ▸ hrn_le_pn)
        by_cases hpr : π_p = π_r
        · rw [ite_eq_left hpr]; exact Nat.le_mul_of_pos_right _ (by linarith)
        · rw [ite_eq_right hpr]; by_cases hpg : π_p = π_g
          · rw [ite_eq_left hpg]; exact Nat.le_mul_of_pos_left _ (by linarith)
          · rw [ite_eq_right hpg, hpn_eq]; exact (Nat.le_mul_of_pos_left _ (by linarith : 0 < gn)).trans (Nat.le_mul_of_pos_right _ (by linarith : 0 < gn))
      · rw [beq_eq_false_iff_ne.mpr hrng, ite_eq_right Bool.false_ne_true]; by_cases hpr : π_p = π_r
        · have hpn_eq : pn = rn := by simp [pn, rn, hpr]
          simp only [hpr, ite_true, hpn_eq, beq_self_eq_true, le_rfl]
        · rw [ite_eq_right hpr]; by_cases hpn_eq_r : pn = rn
          · simp only [hpn_eq_r, beq_self_eq_true, ite_true]; by_cases hpg : π_p = π_g
            · exfalso; exact hrng (hpn_eq_r.symm.trans (by simp [pn, gn, hpg]))
            · rw [ite_eq_right hpg]; exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by linarith : 0 < rn))
          · rw [beq_eq_false_iff_ne.mpr hpn_eq_r, ite_eq_right Bool.false_ne_true]; by_cases hpg : π_p = π_g
            · have hpn_eq : pn = gn := by simp [pn, gn, hpg]
              simp only [hpg, ite_true, hpn_eq, beq_self_eq_true, le_rfl]
            · rw [ite_eq_right hpg]; by_cases hpn_eq_g : pn = gn
              · simp only [hpn_eq_g, beq_self_eq_true, ite_true]; exact Nat.le_mul_of_pos_right _ (by linarith : 0 < gn)
              · rw [beq_eq_false_iff_ne.mpr hpn_eq_g, ite_eq_right Bool.false_ne_true]
/-- **`IG-PSEUDO-4` (Constructive 2D Primorial `smallOmega` Bound):** -/
theorem gaussPrimorial_smallOmega_bound {α : GaussInt} {fs : List (GaussInt × ℕ)} {k : ℕ} (hfac : IsGaussPrimaryFactorization α fs) (hlt : (gaussNormSq α).toNat < 2 * 5 ^ k) : gaussSmallOmegaOf fs ≤ k := by
  have hpow_ge : ∀ (π : GaussInt) (e : ℕ) (B : ℤ), isGaussPrimaryPrime π → 1 ≤ e → B ≤ gaussNormSq π → 0 ≤ B → B.toNat ≤ (gaussNormSq (π ^ e)).toNat := fun π e B hπ he1 hB hB0 => by
    rcases Nat.exists_eq_succ_of_ne_zero (by linarith : e ≠ 0) with ⟨m, rfl⟩
    have h1 : gaussNormSq π ≤ gaussNormSq (π ^ (m + 1)) := by rw [pow_succ, gaussNormSq_mul]; have hm1 := (gaussNormSq_pos_iff _).mpr (pow_ne_zero m ((gaussNormSq_pos_iff π).mp (by linarith [hπ.2.1]))); nlinarith [hπ.2.1]
    rw [← Int.ofNat_le, Int.toNat_of_nonneg hB0, Int.toNat_of_nonneg (gaussNormSq_nonneg _)]; linarith
  have hge_tail : ∀ ls : List (GaussInt × ℕ), (∀ pe ∈ ls, isGaussPrimaryPrime pe.1 ∧ 1 ≤ pe.2 ∧ 5 ≤ gaussNormSq pe.1) → 5 ^ ls.length ≤ (gaussNormSq (gaussSigProd ls)).toNat := fun ls hls => by
    induction ls with | nil => simp [gaussSigProd, gaussNormSq] | cons x xs ih => obtain ⟨hx_pr, hx1, hx5⟩ := hls x List.mem_cons_self; unfold gaussSigProd at ih ⊢; simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ', gaussNormSq_toNat_mul]; exact Nat.mul_le_mul (hpow_ge x.1 x.2 5 hx_pr hx1 hx5 (by norm_num)) (ih fun q hq => hls q (List.mem_cons_of_mem x hq))
  by_contra hgt; have hk1 : k + 1 ≤ gaussSmallOmegaOf fs := Nat.succ_le_of_lt (Nat.lt_of_not_ge hgt)
  obtain ⟨x, xs, rfl⟩ : ∃ x xs, fs = x :: xs := match fs with | [] => False.elim (by simp [gaussSmallOmegaOf] at hgt) | x :: xs => ⟨x, xs, rfl⟩
  obtain ⟨hx_pr, hx1⟩ := hfac.2.1 x List.mem_cons_self
  have hxs5 : ∀ pe ∈ xs, isGaussPrimaryPrime pe.1 ∧ 1 ≤ pe.2 ∧ 5 ≤ gaussNormSq pe.1 := fun pe hpe => by
    obtain ⟨hpe_pr, hpe1⟩ := hfac.2.1 pe (List.mem_cons_of_mem x hpe)
    refine ⟨hpe_pr, hpe1, (gaussPrimaryPrime_normSq_two_or_ge_five hpe_pr).elim (fun h11 => False.elim ?_) id⟩
    have hlt_x := (List.pairwise_cons.mp hfac.1).1 pe hpe; rw [h11] at hlt_x
    have hns11 : gaussNormSq ⟨1, 1⟩ = 2 := by unfold gaussNormSq; norm_num
    exact (gaussPrimaryPrime_normSq_two_or_ge_five hx_pr).elim (fun hx11 => gaussLexLT_irrefl _ (hx11 ▸ hlt_x))
      fun hx5 => by rcases hlt_x with hlt_n | ⟨heq_n, _⟩ <;> [rw [hns11] at hlt_n; rw [hns11] at heq_n] <;> linarith
  obtain ⟨_, _, u, hu, hα⟩ := hfac; have hns_eq : (gaussNormSq α).toNat = (gaussNormSq (gaussSigProd (x :: xs))).toNat := by rw [hα, gaussNormSq_mul, hu, one_mul]
  have hprod : 2 * 5 ^ xs.length ≤ (gaussNormSq (gaussSigProd (x :: xs))).toNat := by unfold gaussSigProd; simp only [List.map_cons, List.prod_cons, gaussNormSq_toNat_mul]; exact Nat.mul_le_mul (hpow_ge x.1 x.2 2 hx_pr hx1 hx_pr.2.1 (by norm_num)) (hge_tail xs hxs5)
  have hpow_le : 2 * 5 ^ k ≤ 2 * 5 ^ xs.length := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by norm_num) (by unfold gaussSmallOmegaOf at hk1; simp at hk1; linarith)); linarith
/-- **`IG-PSEUDO-5` (`ESR4` Incidence = Covered + Excess & Square-Cutoff Pseudoprime Separation):** -/
theorem gaussESR4_and_pseudoprime_squareCutoff_separation (M : GaussInt) (S J : Finset GaussInt) (α : GaussInt) (hQ : gaussInPrimaryQ1 α) (h2 : 2 ≤ gaussNormSq α) (B : ℤ) :
    (let C := S.filter (fun R => (gaussPairProperSupport M R J).Nonempty)
     (∑ π ∈ J, (S.filter (fun R => π ∈ gaussPairProperSupport M R J)).card) = C.card + ∑ R ∈ C, ((gaussPairProperSupport M R J).card - 1)) ∧
    (isGaussPrimaryPrime α → ∀ π : GaussInt, gaussInPrimaryQ1 π → 2 ≤ gaussNormSq π → gaussNormSq π * gaussNormSq π ≤ gaussNormSq α → gaussSquareCutoffPrimaryPulse π α = 0) ∧
    (¬ isGaussPrimaryPrime α → (∀ π : GaussInt, isGaussPrimaryPrime π → gaussNormSq π ≤ B → ¬ (π ∣ α)) →
      ∃ π : GaussInt, isGaussPrimaryPrime π ∧ B < gaussNormSq π ∧ gaussNormSq π * gaussNormSq π ≤ gaussNormSq α ∧ gaussSquareCutoffPrimaryPulse π α = 1) := by
  refine ⟨?_, (gaussPrimaryPrime_iff_zero_squareCutoff_pulses hQ h2).mp, fun hnp hcop => ?_⟩
  · set C := S.filter (fun R => (gaussPairProperSupport M R J).Nonempty)
    have hswap : (∑ π ∈ J, (S.filter (fun R => π ∈ gaussPairProperSupport M R J)).card) = ∑ R ∈ S, (J.filter (fun π => π ∈ gaussPairProperSupport M R J)).card := by simp_rw [Finset.card_filter]; exact Finset.sum_comm
    have hsubJ : ∀ R : GaussInt, J.filter (fun π => π ∈ gaussPairProperSupport M R J) = gaussPairProperSupport M R J := fun R => by ext π; simp only [Finset.mem_filter, and_iff_right_iff_imp]; intro hπ; exact (Finset.mem_union.mp hπ).elim (fun hL => (Finset.mem_filter.mp hL).1) (fun hU => (Finset.mem_filter.mp hU).1)
    rw [hswap]; simp_rw [hsubJ]; have hsplit : (∑ R ∈ S, (gaussPairProperSupport M R J).card) = ∑ R ∈ C, (gaussPairProperSupport M R J).card := by symm; refine Finset.sum_subset (Finset.filter_subset _ S) fun R hRS hnotC => ?_; exact Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp fun hne => hnotC (Finset.mem_filter.mpr ⟨hRS, hne⟩))
    rw [hsplit, show C.card + ∑ R ∈ C, ((gaussPairProperSupport M R J).card - 1) = ∑ R ∈ C, (1 + ((gaussPairProperSupport M R J).card - 1)) by rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]]
    exact Finset.sum_congr rfl fun R hRC => (Nat.add_sub_of_le (Finset.card_pos.mpr (Finset.mem_filter.mp hRC).2)).symm
  · obtain ⟨π, hlpf⟩ := exists_isGaussLPF h2; obtain ⟨cof, hfac⟩ := hlpf.2.1; obtain ⟨hsq_cut, _⟩ := gaussLPF_square_cutoff hQ h2 hnp hlpf hfac
    exact ⟨π, hlpf.1, by by_contra hle; exact hcop π hlpf.1 (not_lt.mp hle) hlpf.2.1, hsq_cut, by unfold gaussSquareCutoffPrimaryPulse; exact ite_eq_left ⟨hlpf.1.1, hlpf.1.2.1, hsq_cut, hlpf.2.1⟩⟩
/-- Bridge to rational `LimitsAndBounds.PseudoLPFownershipRules` & `PseudoGPFownershipRules` (`#066`, `#068`, `#155`). -/
theorem pseudoOwnershipRules_rational_bridge {n M e : ℕ} (hn : 2 ≤ n) (hc : LimitsAndBounds.CompositeKnowledgeRules.IsProperComposite n)
    (hpsq : ExactSpecies.PseudoExactSpeciesDefinitions.pseudoSpeciesOf n = .PS_SQ) (S J : Finset ℕ) :
    (2 ≤ Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n (LimitsAndBounds.LPFownershipRules.lpfOf n) ∧ Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n (LimitsAndBounds.LPFownershipRules.lpfOf n) % 2 = 0) ∧
    (1 < LimitsAndBounds.PseudoGPFownershipRules.localHistoryCount e ↔ e = 4 ∨ 6 ≤ e) ∧
    (sqExp e ≤ 1 ↔ e ≠ 4 ∧ e ≤ 5) ∧
    (let C := S.filter (fun R => (LimitsAndBounds.PseudoLPFownershipRules.pairProperSupport M R J).Nonempty)
     (∑ q ∈ J, (S.filter (fun R => q ∈ LimitsAndBounds.PseudoLPFownershipRules.pairProperSupport M R J)).card) = C.card + ∑ R ∈ C, ((LimitsAndBounds.PseudoLPFownershipRules.pairProperSupport M R J).card - 1)) :=
  ⟨LimitsAndBounds.PseudoLPFownershipRules.lpf_cofactor_chain2PseudoSquare_imp_even_power hc hpsq,
    (LimitsAndBounds.PseudoGPFownershipRules.historySurplus_telescoping_and_altHistory_onsets (H := n) (r := 2) (p := 2) (g := 2) (e := e) hn).1,
    LimitsAndBounds.PrimorialLittleOmegaAndLPFGPFHistoryBounds.sqExp_le_one_iff_no_alt_history e, (LimitsAndBounds.PseudoLPFownershipRules.esr4_stage_incidence_eq_covered_add_excess M S J).1⟩
-- SECTION 4: `IG-LPF-GUARD-1` (`1 + 2i` vs `2 + i` NORM-5 TIE-BREAKING)
private lemma norm5_prime_helper {π : GaussInt} (hQ : gaussInPrimaryQ1 π) (h5 : gaussNormSq π = 5) : isGaussPrimaryPrime π := by
  rw [gaussPrime_iff_squareCutoff hQ (by rw [h5]; norm_num)]; intro δ _ hδ2 hsq hdvd
  have hδ_eq2 : gaussNormSq δ = 2 := (le_or_gt (gaussNormSq δ) 2).elim (fun hle => le_antisymm hle hδ2) fun _ => by rw [h5] at hsq; exfalso; nlinarith
  obtain ⟨k, hk⟩ := gaussNormSq_dvd_of_dvd hdvd; rw [h5, hδ_eq2] at hk; rcases le_or_gt k 2 with _ | _ <;> linarith
/-- **`IG-LPF-GUARD-1` (Norm-5 Conjugate Tie-Breaking `1 + 2i ≺ 2 + i`):** -/
theorem ig_lpf_guard1_norm5_conjugate_tie_breaking :
    gaussNormSq ⟨1, 2⟩ = 5 ∧ gaussNormSq ⟨2, 1⟩ = 5 ∧ isGaussPrimaryPrime ⟨1, 2⟩ ∧ isGaussPrimaryPrime ⟨2, 1⟩ ∧ gaussLexLT ⟨1, 2⟩ ⟨2, 1⟩ ∧
    ¬ ((⟨1, 2⟩ : GaussInt) ∣ ⟨2, 1⟩) ∧ ¬ ((⟨2, 1⟩ : GaussInt) ∣ ⟨1, 2⟩) ∧ (⟨5, 0⟩ : GaussInt) = (-gaussI) * ⟨1, 2⟩ * ⟨2, 1⟩ ∧
    IsGaussLPF ⟨1, 2⟩ ⟨5, 0⟩ ∧ IsGaussGPF ⟨2, 1⟩ ⟨5, 0⟩ ∧ (⟨5, 10⟩ : GaussInt) = (-gaussI) * ⟨1, 2⟩ ^ 2 * ⟨2, 1⟩ ∧ IsGaussLPF ⟨1, 2⟩ ⟨5, 10⟩ ∧ IsGaussGPF ⟨2, 1⟩ ⟨5, 10⟩ := by
  have hp12 := @norm5_prime_helper ⟨1, 2⟩ ⟨by norm_num, by norm_num⟩ (by unfold gaussNormSq; norm_num)
  have hp21 := @norm5_prime_helper ⟨2, 1⟩ ⟨by norm_num, by norm_num⟩ (by unfold gaussNormSq; norm_num)
  have hlt : gaussLexLT ⟨1, 2⟩ ⟨2, 1⟩ := Or.inr ⟨by unfold gaussNormSq; norm_num, Or.inl (by norm_num)⟩
  have hnd12 : ¬ ((⟨1, 2⟩ : GaussInt) ∣ ⟨2, 1⟩) := by rintro ⟨γ, hγ⟩; have hr := congrArg GaussInt.re hγ; have hi := congrArg GaussInt.im hγ; simp only [gauss_mul_re, gauss_mul_im] at hr hi; have h5 : 5 * γ.re = 4 := (by linarith); rcases le_or_gt γ.re 0 with _ | _ <;> linarith
  have hnd21 : ¬ ((⟨2, 1⟩ : GaussInt) ∣ ⟨1, 2⟩) := by rintro ⟨γ, hγ⟩; have hr := congrArg GaussInt.re hγ; have hi := congrArg GaussInt.im hγ; simp only [gauss_mul_re, gauss_mul_im] at hr hi; have h5 : 5 * γ.re = 4 := (by linarith); rcases le_or_gt γ.re 0 with _ | _ <;> linarith
  have hpw2 : ∀ e₁ e₂ : ℕ, ([(⟨1, 2⟩, e₁), (⟨2, 1⟩, e₂)] : List (GaussInt × ℕ)).Pairwise (fun a b => gaussLexLT a.1 b.1) := fun _ _ =>
    List.pairwise_cons.mpr ⟨fun pe hpe => by rw [List.mem_singleton.mp hpe]; exact hlt, List.pairwise_cons.mpr ⟨fun _ hm => by simp at hm, List.Pairwise.nil⟩⟩
  have hfac5 : IsGaussPrimaryFactorization ⟨5, 0⟩ [(⟨1, 2⟩, 1), (⟨2, 1⟩, 1)] := ⟨hpw2 1 1, fun pe hpe => (List.mem_cons.mp hpe).elim (by rintro rfl; exact ⟨hp12, le_rfl⟩) (fun h => by rw [List.mem_singleton.mp h]; exact ⟨hp21, le_rfl⟩), ⟨-gaussI, by simp [gaussNormSq, gaussI], by unfold gaussSigProd; ext <;> simp [gaussI]⟩⟩
  have hfac125 : IsGaussPrimaryFactorization ⟨5, 10⟩ [(⟨1, 2⟩, 2), (⟨2, 1⟩, 1)] := ⟨hpw2 2 1, fun pe hpe => (List.mem_cons.mp hpe).elim (by rintro rfl; exact ⟨hp12, by norm_num⟩) (fun h => by rw [List.mem_singleton.mp h]; exact ⟨hp21, le_rfl⟩), ⟨-gaussI, by simp [gaussNormSq, gaussI], by unfold gaussSigProd; ext <;> simp [gaussI, pow_two]⟩⟩
  refine ⟨by unfold gaussNormSq; norm_num, by unfold gaussNormSq; norm_num, hp12, hp21, hlt, hnd12, hnd21, by ext <;> simp [gaussI], isGaussLPF_of_factorization_head hfac5,
    isGaussGPF_of_factorization_last (pre := [(⟨1, 2⟩, 1)]) (e_g := 1) hfac5, by ext <;> simp [gaussI, pow_two], isGaussLPF_of_factorization_head hfac125,
    isGaussGPF_of_factorization_last (pre := [(⟨1, 2⟩, 2)]) (e_g := 1) hfac125⟩
-- SECTION 5: `IG-LPF-GUARD-2` (`D = 23` NON-UFD IDEAL-NORM LPF/GPF OWNERSHIP)
def idealLexLT {D : ℕ} (I J : IdealHNF D) : Prop := idealNorm I < idealNorm J ∨ (idealNorm I = idealNorm J ∧ (I.b < J.b ∨ (I.b = J.b ∧ I.c < J.c)))
def idealLexLE {D : ℕ} (I J : IdealHNF D) : Prop := idealLexLT I J ∨ I = J
def d23Factors : List (IdealHNF 23) := [⟨2, 0, 1⟩, ⟨2, 1, 1⟩, ⟨3, 0, 1⟩, ⟨3, 2, 1⟩]
/-- **`IG-LPF-GUARD-2` (`D = 23` Non-UFD Ideal-Norm LPF/GPF Placement via `#01`):** -/
theorem ig_lpf_guard2_d23_ideal_hnf_ownership :
    (∀ a b : ℤ, a * a + a * b + 6 * (b * b) ≠ 2 ∧ a * a + a * b + 6 * (b * b) ≠ 3) ∧ ¬ IsValidIdealHNF 23 ⟨3, 1, 1⟩ ∧
    (∀ I ∈ d23Factors, IsValidIdealHNF 23 I) ∧ IsValidIdealHNF 23 ⟨6, 0, 6⟩ ∧
    idealMul (idealMul (idealMul (⟨2, 0, 1⟩ : IdealHNF 23) ⟨2, 1, 1⟩) ⟨3, 0, 1⟩) ⟨3, 2, 1⟩ = ⟨6, 0, 6⟩ ∧
    idealNorm (idealMul (idealMul (⟨2, 0, 1⟩ : IdealHNF 23) ⟨2, 1, 1⟩) (idealMul ⟨3, 0, 1⟩ ⟨3, 2, 1⟩)) = 2 * 2 * (3 * 3) ∧ idealNorm (idealMul (⟨2, 0, 1⟩ : IdealHNF 23) ⟨2, 1, 1⟩) = 2 * 2 ∧
    idealNorm (idealMul (⟨3, 0, 1⟩ : IdealHNF 23) ⟨3, 2, 1⟩) = 3 * 3 ∧ idealNorm (idealMul (⟨2, 0, 2⟩ : IdealHNF 23) ⟨3, 0, 3⟩) = 4 * 9 ∧
    (idealLexLT (⟨2, 0, 1⟩ : IdealHNF 23) ⟨2, 1, 1⟩ ∧ idealLexLT (⟨2, 1, 1⟩ : IdealHNF 23) ⟨3, 0, 1⟩ ∧ idealLexLT (⟨3, 0, 1⟩ : IdealHNF 23) ⟨3, 2, 1⟩) ∧
    (∀ I ∈ d23Factors, idealLexLE (⟨2, 0, 1⟩ : IdealHNF 23) I ∧ idealLexLE I ⟨3, 2, 1⟩) := by
  have hm := d23_valid_prime_ideals_and_exact_mul; have hnorm := idealNorm_idealMul_d23
  refine ⟨d23_element_nonUFD_counterexample.1, d23_invalid_hnf_311, ?_, hm.1.2.2.2.2, hm.2.2.2.2, by rw [hm.2.2.2.1]; norm_num [idealNorm], by rw [hnorm.1]; norm_num [idealNorm], by rw [hnorm.2.1]; norm_num [idealNorm], by rw [hnorm.2.2]; norm_num [idealNorm], ⟨Or.inr ⟨by norm_num [idealNorm], Or.inl (by norm_num)⟩, Or.inl (by norm_num [idealNorm]), Or.inr ⟨by norm_num [idealNorm], Or.inl (by norm_num)⟩⟩, ?_⟩
  · intro I hI; simp only [d23Factors, List.mem_cons, List.not_mem_nil, or_false] at hI; rcases hI with rfl | rfl | rfl | rfl <;> [exact hm.1.1; exact hm.1.2.1; exact hm.1.2.2.1; exact hm.1.2.2.2.1]
  · intro I hI; simp only [d23Factors, List.mem_cons, List.not_mem_nil, or_false] at hI
    rcases hI with rfl | rfl | rfl | rfl <;> [exact ⟨Or.inr rfl, Or.inl (Or.inl (by norm_num [idealNorm]))⟩; exact ⟨Or.inl (Or.inr ⟨by norm_num [idealNorm], Or.inl (by norm_num)⟩), Or.inl (Or.inl (by norm_num [idealNorm]))⟩; exact ⟨Or.inl (Or.inl (by norm_num [idealNorm])), Or.inl (Or.inr ⟨by norm_num [idealNorm], Or.inl (by norm_num)⟩)⟩; exact ⟨Or.inl (Or.inl (by norm_num [idealNorm])), Or.inr rfl⟩]
end
end ExactFlickerTheorem.RiemannHypothesis.Research.ImaginaryLPFGPFOwnershipRulesBridge
