module

public import FTDM_Orthogonal_WaveModulator.BurauPseudoGapRepresentation
public import RiemannHypothesis.Research.ImaginaryLPFGPFOwnershipRulesBridge
public import RiemannHypothesis.Research.ImaginaryNativeOmegaAndFlatteningBridge
public import RiemannHypothesis.Research.GaussianAnchorBisectionBridge

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.ImaginaryPvenWellOrderAndBurauGapBridge

@[expose] public section

open ExactFlickerTheorem.Topologies.Domains.SignedIntegerDomains ExactFlickerTheorem.Topologies.Domains.PvenDomains ExactFlickerTheorem.FTDM_Orthogonal_WaveModulator.BurauPseudoGapRepresentation ExactFlickerTheorem.RiemannHypothesis.Research.ImaginaryModularSignatureAndSpeciesBridge ExactFlickerTheorem.RiemannHypothesis.Research.GaussianSpeciesRSCAndHNFBridge ExactFlickerTheorem.RiemannHypothesis.Research.ImaginaryCoordinateGridAndWaveShearBridge ExactFlickerTheorem.RiemannHypothesis.Research.ImaginaryCubePhaseFTDMAndExactFlickerBridge ExactFlickerTheorem.RiemannHypothesis.Research.ImaginaryPrimePulseGeneratorBridge ExactFlickerTheorem.RiemannHypothesis.Research.ImaginaryLPFGPFOwnershipRulesBridge ExactFlickerTheorem.RiemannHypothesis.Research.ImaginaryNativeOmegaAndFlatteningBridge ExactFlickerTheorem.RiemannHypothesis.Research.GaussianAnchorBisectionBridge
/-!
# Imaginary Pven Well-Order (`ℤ[ω]`/`ℤ[i]`/`D=23`) & Burau Gap Polynomial Bridge (`LAW-4` Pure Discrete)
Pure-discrete bridge (`0` real/complex imports) delivering `#14a`:
Eisenstein LPF/GPF `(N,a,b)` & owner partition, `PVEN-GUARD-E1`, window `IG-LPF-5`, `PVEN-GUARD-CONJ`, and `#055` 1D/2D `FPSK` gap polynomials. -/
-- SECTION 1: EISENSTEIN WELL-ORDERED LPF/GPF & CLIPPED OWNER PARTITION
def eisenLexKey (z : EisenInt) : ℤ × ℤ × ℤ := (eisenNormSq z, z.re, z.om)
def eisenLexLT (a b : EisenInt) : Prop :=
  eisenNormSq a < eisenNormSq b ∨ (eisenNormSq a = eisenNormSq b ∧ (a.re < b.re ∨ (a.re = b.re ∧ a.om < b.om)))
def eisenLexLE (a b : EisenInt) : Prop := eisenLexLT a b ∨ a = b

instance instDecidableRelEisenLexLT : DecidableRel eisenLexLT := fun a b =>
  decidable_of_iff
    (eisenNormSq a < eisenNormSq b ∨
      (eisenNormSq a = eisenNormSq b ∧ (a.re < b.re ∨ (a.re = b.re ∧ a.om < b.om))))
    Iff.rfl
instance instDecidableRelEisenLexLE : DecidableRel eisenLexLE := fun a b =>
  decidable_of_iff (eisenLexLT a b ∨ a = b) Iff.rfl

theorem eisenLexLT_irrefl (a : EisenInt) : ¬ eisenLexLT a a := by rintro (h | ⟨_, h | ⟨_, h⟩⟩) <;> linarith

theorem eisenLexLT_trans {a b c : EisenInt} (hab : eisenLexLT a b) (hbc : eisenLexLT b c) : eisenLexLT a c := by
  rcases hab with hn1 | ⟨hn1, hr1 | ⟨hr1, ho1⟩⟩ <;> rcases hbc with hn2 | ⟨hn2, hr2 | ⟨hr2, ho2⟩⟩ <;>
    first | exact Or.inl (lt_trans hn1 hn2) | exact Or.inl (hn2 ▸ hn1) | exact Or.inl (hn1 ▸ hn2) |
      exact Or.inr ⟨hn1.trans hn2, Or.inl (lt_trans hr1 hr2)⟩ | exact Or.inr ⟨hn1.trans hn2, Or.inl (hr2 ▸ hr1)⟩ |
      exact Or.inr ⟨hn1.trans hn2, Or.inl (hr1 ▸ hr2)⟩ | exact Or.inr ⟨hn1.trans hn2, Or.inr ⟨hr1.trans hr2, lt_trans ho1 ho2⟩⟩

theorem eisenLexLT_trichotomy (a b : EisenInt) : eisenLexLT a b ∨ a = b ∨ eisenLexLT b a := by
  rcases lt_trichotomy (eisenNormSq a) (eisenNormSq b) with hn | hn | hn
  · exact Or.inl (Or.inl hn)
  · rcases lt_trichotomy a.re b.re with hr | hr | hr
    · exact Or.inl (Or.inr ⟨hn, Or.inl hr⟩)
    · rcases lt_trichotomy a.om b.om with ho | ho | ho <;>
        first | exact Or.inl (Or.inr ⟨hn, Or.inr ⟨hr, ho⟩⟩) | exact Or.inr (Or.inl (EisenInt.ext hr ho)) | exact Or.inr (Or.inr (Or.inr ⟨hn.symm, Or.inr ⟨hr.symm, ho⟩⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨hn.symm, Or.inl hr⟩))
  · exact Or.inr (Or.inr (Or.inl hn))

theorem eisenLexLE_antisymm {a b : EisenInt} (hab : eisenLexLE a b) (hba : eisenLexLE b a) : a = b :=
  hab.elim (fun h1 => hba.elim (fun h2 => False.elim (eisenLexLT_irrefl a (eisenLexLT_trans h1 h2))) Eq.symm) id
private lemma eisenLexLE_total (a b : EisenInt) : eisenLexLE a b ∨ eisenLexLE b a := by
  rcases eisenLexLT_trichotomy a b with h | rfl | h <;> [exact Or.inl (Or.inl h); exact Or.inl (Or.inr rfl); exact Or.inr (Or.inl h)]
private lemma eisenLexLE_trans {a b c : EisenInt} (hab : eisenLexLE a b) (hbc : eisenLexLE b c) : eisenLexLE a c :=
  hab.elim (fun h1 => hbc.elim (fun h2 => Or.inl (eisenLexLT_trans h1 h2)) (fun h => h ▸ Or.inl h1)) (· ▸ hbc)
private lemma eisenLexLE_norm_le {a b : EisenInt} (h : eisenLexLE a b) : eisenNormSq a ≤ eisenNormSq b := by
  rcases h with (hlt | ⟨heq, _⟩) | rfl <;> [exact hlt.le; exact heq.le; exact le_rfl]

def IsEisenLPF (π α : EisenInt) : Prop := isEisenPrimaryPrime π ∧ π ∣ α ∧ ∀ q : EisenInt, isEisenPrimaryPrime q → q ∣ α → eisenLexLE π q
def IsEisenGPF (π α : EisenInt) : Prop := isEisenPrimaryPrime π ∧ π ∣ α ∧ ∀ q : EisenInt, isEisenPrimaryPrime q → q ∣ α → eisenLexLE q π
theorem isEisenLPF_unique {π₁ π₂ α : EisenInt} (h₁ : IsEisenLPF π₁ α) (h₂ : IsEisenLPF π₂ α) : π₁ = π₂ :=
  eisenLexLE_antisymm (h₁.2.2 π₂ h₂.1 h₂.2.1) (h₂.2.2 π₁ h₁.1 h₁.2.1)
theorem isEisenGPF_unique {π₁ π₂ α : EisenInt} (h₁ : IsEisenGPF π₁ α) (h₂ : IsEisenGPF π₂ α) : π₁ = π₂ :=
  eisenLexLE_antisymm (h₂.2.2 π₁ h₁.1 h₁.2.1) (h₁.2.2 π₂ h₂.1 h₂.2.1)

private lemma eisen_mul_conj_local (π : EisenInt) : π * eisenConj π = ⟨eisenNormSq π, 0⟩ := by
  ext <;> [ (simp [eisenConj, eisenNormSq]; ring); (simp [eisenConj]; ring) ]
private lemma eisenNormSq_le_of_dvd {a b : EisenInt} (hb : b ≠ 0) (h : a ∣ b) : eisenNormSq a ≤ eisenNormSq b := by
  rcases h with ⟨c, rfl⟩; have hc1 : 1 ≤ eisenNormSq c := (eisenNormSq_pos_iff c).mpr fun h0 => hb (by rw [h0, mul_zero])
  rw [eisenNormSq_mul]; nlinarith [eisenNormSq_nonneg a]
private lemma eisenUnit_eq_one_of_S6 {u x y : EisenInt} (hx : eisenInPrimaryS6 x) (hy : eisenInPrimaryS6 y)
    (hu : eisenNormSq u = 1) (heq : x = u * y) : u = 1 := by
  rcases (eisenNormSq_eq_one_iff u).mp hu with rfl | rfl | rfl | rfl | rfl | rfl
  · rfl
  all_goals (exfalso; have hx1 := hx.1; have hx2 := hx.2; rw [heq] at hx1 hx2; simp only [eisen_mul_re, eisen_mul_om, eisen_neg_re, eisen_neg_om, eisen_one_re, eisen_one_om, eisenZeta6] at hx1 hx2; linarith [hy.1, hy.2])

private lemma eisen_primeList_support {α : EisenInt} (h2 : 2 ≤ eisenNormSq α) :
    ∃ ps : List EisenInt, ps ≠ [] ∧ (∀ π ∈ ps, isEisenPrimaryPrime π ∧ π ∣ α) ∧ ∀ q : EisenInt, isEisenPrimaryPrime q → q ∣ α → q ∈ ps := by
  obtain ⟨ps, hpr, u, hu, hα⟩ := exists_isEisenPrimeList (eisenNormSq α).toNat α rfl (by linarith)
  have hne : ps ≠ [] := fun h0 => by rw [h0, List.prod_nil, mul_one] at hα; rw [hα, hu] at h2; linarith
  have huc : u * eisenConj u = 1 := by rw [eisen_mul_conj_local, hu]; rfl
  have hdvd_ps : ∀ π ∈ ps, π ∣ α := fun π hπ => by
    have hp_prod : π ∣ ps.prod := by
      clear hpr hα hne; induction ps with | nil => simp at hπ | cons x xs ih =>
        rw [List.prod_cons]; exact (List.mem_cons.mp hπ).elim (· ▸ dvd_mul_right _ _) (fun hx => dvd_mul_of_dvd_right (ih hx) _)
    rcases hp_prod with ⟨k, hk⟩; exact ⟨u * k, by rw [hα, hk]; ring⟩
  refine ⟨ps, hne, fun π hπ => ⟨hpr π hπ, hdvd_ps π hπ⟩, fun q hq hqα => ?_⟩
  have hqp : q ∣ ps.prod := by rcases hqα with ⟨k, hk⟩; exact ⟨eisenConj u * k, by rw [← one_mul ps.prod, ← huc, mul_comm u, mul_assoc, ← hα, hk]; ring⟩
  have h1ne : (1 : EisenInt) ≠ 0 := fun h0 => by have := congrArg EisenInt.re h0; norm_num at this
  clear hα hne hdvd_ps; induction ps with
  | nil => exfalso; have h1 : eisenNormSq q ≤ 1 := (by rw [List.prod_nil] at hqp; simpa [eisenNormSq] using eisenNormSq_le_of_dvd h1ne hqp); linarith [hq.2.1]
  | cons x xs ih =>
    rw [List.prod_cons] at hqp
    exact (isEisenPrimaryPrime_dvd_mul hq hqp).elim
      (fun hqx => by rw [(hpr x List.mem_cons_self).2.2 q hq.1 hq.2.1 hqx]; exact List.mem_cons_self)
      (fun hqxs => List.mem_cons_of_mem x (ih (fun r hr => hpr r (List.mem_cons_of_mem x hr)) hqxs))

private lemma list_exists_extremum {α : Type*} (R : α → α → Prop) (h_refl : ∀ x, R x x) (h_tot : ∀ x y, R x y ∨ R y x) (h_tr : ∀ x y z, R x y → R y z → R x z) :
    ∀ l : List α, l ≠ [] → ∃ π ∈ l, ∀ q ∈ l, R π q
  | [], h => absurd rfl h
  | [a], _ => ⟨a, List.mem_cons_self, fun q hq => (List.mem_singleton.mp hq) ▸ h_refl a⟩
  | a :: b :: rest, _ => by
    obtain ⟨π, hπm, hπmin⟩ := list_exists_extremum R h_refl h_tot h_tr (b :: rest) (by simp)
    rcases h_tot a π with h | h
    · exact ⟨a, List.mem_cons_self, fun q hq => (List.mem_cons.mp hq).elim (· ▸ h_refl a) (fun hm => h_tr a π q h (hπmin q hm))⟩
    · exact ⟨π, List.mem_cons_of_mem a hπm, fun q hq => (List.mem_cons.mp hq).elim (· ▸ h) (hπmin q)⟩

theorem exists_isEisenLPF {α : EisenInt} (h2 : 2 ≤ eisenNormSq α) : ∃ π : EisenInt, IsEisenLPF π α := by
  obtain ⟨ps, hne, hmem, hcov⟩ := eisen_primeList_support h2
  obtain ⟨π, hπm, hπmin⟩ := list_exists_extremum eisenLexLE (fun _ => Or.inr rfl) eisenLexLE_total (fun _ _ _ => eisenLexLE_trans) ps hne
  exact ⟨π, (hmem π hπm).1, (hmem π hπm).2, fun q hq hqd => hπmin q (hcov q hq hqd)⟩

theorem exists_isEisenGPF {α : EisenInt} (h2 : 2 ≤ eisenNormSq α) : ∃ π : EisenInt, IsEisenGPF π α := by
  obtain ⟨ps, hne, hmem, hcov⟩ := eisen_primeList_support h2
  obtain ⟨π, hπm, hπmax⟩ := list_exists_extremum (fun x y => eisenLexLE y x) (fun _ => Or.inr rfl) (fun x y => eisenLexLE_total y x) (fun _ _ _ h1 h2 => eisenLexLE_trans h2 h1) ps hne
  exact ⟨π, (hmem π hπm).1, (hmem π hπm).2, fun q hq hqd => hπmax q (hcov q hq hqd)⟩

@[simp] private lemma iteBool_eq_true_pven (P : Prop) [Decidable P] : (if P then true else false) = true ↔ P := by
  split_ifs with h <;> simp [h]

def eisenBoxDivisorList (α : EisenInt) : List EisenInt :=
  let N := (eisenNormSq α).toNat
  ((List.range N).flatMap fun (i : ℕ) =>
    (List.range (N + 1)).map fun (j : ℕ) => (⟨(i : ℤ) + 1, (j : ℤ)⟩ : EisenInt)).filter
      (fun q => if isEisenPrimaryPrime q ∧ q ∣ α then true else false)

private lemma mem_eisenBoxDivisorList_iff {α q : EisenInt} (hα : α ≠ 0) :
    q ∈ eisenBoxDivisorList α ↔ isEisenPrimaryPrime q ∧ q ∣ α := by
  unfold eisenBoxDivisorList; rw [List.mem_filter]; constructor
  · rintro ⟨_, h⟩; exact (iteBool_eq_true_pven _).mp h
  · rintro ⟨hq, hqd⟩
    have hle : eisenNormSq q ≤ eisenNormSq α := eisenNormSq_le_of_dvd hα hqd
    have hre_le : q.re ≤ eisenNormSq q := by
      have h1 : 1 ≤ q.re - q.om := by linarith [hq.1.1]
      have hre0 : 0 ≤ q.re := by linarith [hq.1.2]
      unfold eisenNormSq; nlinarith [mul_self_nonneg q.om]
    refine ⟨?_, (iteBool_eq_true_pven _).mpr ⟨hq, hqd⟩⟩
    rw [List.mem_flatMap]; refine ⟨(q.re - 1).toNat, List.mem_range.mpr ?_, ?_⟩
    · rw [← Int.ofNat_lt, Int.toNat_of_nonneg (by linarith [hq.1.1, hq.1.2]), Int.toNat_of_nonneg (eisenNormSq_nonneg α)]; linarith
    · rw [List.mem_map]; refine ⟨q.om.toNat, List.mem_range.mpr ?_, ?_⟩
      · rw [← Int.ofNat_lt, Int.toNat_of_nonneg hq.1.2, Nat.cast_add, Nat.cast_one, Int.toNat_of_nonneg (eisenNormSq_nonneg α)]; linarith [hq.1.1]
      · ext <;> [ (dsimp only; rw [Int.toNat_of_nonneg (by linarith [hq.1.1, hq.1.2] : 0 ≤ q.re - 1)]; ring); exact Int.toNat_of_nonneg hq.1.2 ]

def eisenMinLexList : EisenInt → List EisenInt → EisenInt
  | m, [] => m
  | m, x :: xs => eisenMinLexList (if eisenLexLT x m then x else m) xs

def eisenMaxLexList : EisenInt → List EisenInt → EisenInt
  | m, [] => m
  | m, x :: xs => eisenMaxLexList (if eisenLexLT m x then x else m) xs

private lemma eisenMinLexList_spec : ∀ (xs : List EisenInt) (m : EisenInt),
    eisenMinLexList m xs ∈ m :: xs ∧ ∀ q ∈ m :: xs, eisenLexLE (eisenMinLexList m xs) q
  | [], m => ⟨List.mem_cons_self, fun q hq => (List.mem_singleton.mp hq) ▸ Or.inr rfl⟩
  | x :: rest, m => by
    simp only [eisenMinLexList]; by_cases hxm : eisenLexLT x m
    · rw [ite_eq_left hxm]; obtain ⟨hm, hall⟩ := eisenMinLexList_spec rest x
      refine ⟨(List.mem_cons.mp hm).elim (fun heq => by rw [heq]; exact List.mem_cons_of_mem m List.mem_cons_self) (fun hr => List.mem_cons_of_mem m (List.mem_cons_of_mem x hr)), fun q hq => ?_⟩
      rcases List.mem_cons.mp hq with rfl | hq'
      · exact (hall x List.mem_cons_self).elim (fun h => Or.inl (eisenLexLT_trans h hxm)) (fun h => by rw [h]; exact Or.inl hxm)
      · exact hall q hq'
    · rw [ite_eq_right hxm]; obtain ⟨hm, hall⟩ := eisenMinLexList_spec rest m
      refine ⟨(List.mem_cons.mp hm).elim (fun heq => by rw [heq]; exact List.mem_cons_self) (fun hr => List.mem_cons_of_mem m (List.mem_cons_of_mem x hr)), fun q hq => ?_⟩
      rcases List.mem_cons.mp hq with rfl | hq'; exact hall q List.mem_cons_self
      rcases List.mem_cons.mp hq' with rfl | hq''
      · exact (eisenLexLT_trichotomy q m).elim (fun h => absurd h hxm) (fun h => h.elim (fun heq => heq ▸ hall m List.mem_cons_self) (fun hgt => (hall m List.mem_cons_self).elim (fun h => Or.inl (eisenLexLT_trans h hgt)) (fun h => by rw [h]; exact Or.inl hgt)))
      · exact hall q (List.mem_cons_of_mem m hq'')

private lemma eisenMaxLexList_spec : ∀ (xs : List EisenInt) (m : EisenInt),
    eisenMaxLexList m xs ∈ m :: xs ∧ ∀ q ∈ m :: xs, eisenLexLE q (eisenMaxLexList m xs)
  | [], m => ⟨List.mem_cons_self, fun q hq => (List.mem_singleton.mp hq) ▸ Or.inr rfl⟩
  | x :: rest, m => by
    simp only [eisenMaxLexList]; by_cases hmx : eisenLexLT m x
    · rw [ite_eq_left hmx]; obtain ⟨hm, hall⟩ := eisenMaxLexList_spec rest x
      refine ⟨(List.mem_cons.mp hm).elim (fun heq => by rw [heq]; exact List.mem_cons_of_mem m List.mem_cons_self) (fun hr => List.mem_cons_of_mem m (List.mem_cons_of_mem x hr)), fun q hq => ?_⟩
      rcases List.mem_cons.mp hq with rfl | hq'
      · exact (hall x List.mem_cons_self).elim (fun h => Or.inl (eisenLexLT_trans hmx h)) (fun h => by rw [← h]; exact Or.inl hmx)
      · exact hall q hq'
    · rw [ite_eq_right hmx]; obtain ⟨hm, hall⟩ := eisenMaxLexList_spec rest m
      refine ⟨(List.mem_cons.mp hm).elim (fun heq => by rw [heq]; exact List.mem_cons_self) (fun hr => List.mem_cons_of_mem m (List.mem_cons_of_mem x hr)), fun q hq => ?_⟩
      rcases List.mem_cons.mp hq with rfl | hq'; exact hall q List.mem_cons_self
      rcases List.mem_cons.mp hq' with rfl | hq''
      · exact (eisenLexLT_trichotomy m q).elim (fun h => absurd h hmx) (fun h => h.elim (fun heq => heq ▸ hall m List.mem_cons_self) (fun hgt => (hall m List.mem_cons_self).elim (fun h => Or.inl (eisenLexLT_trans hgt h)) (fun h => by rw [← h]; exact Or.inl hgt)))
      · exact hall q (List.mem_cons_of_mem m hq'')

def eisenLPFOf (α : EisenInt) : EisenInt :=
  if 2 ≤ eisenNormSq α then
    match eisenBoxDivisorList α with
    | [] => 0
    | d :: ds => eisenMinLexList d ds
  else 0

def eisenGPFOf (α : EisenInt) : EisenInt :=
  if 2 ≤ eisenNormSq α then
    match eisenBoxDivisorList α with
    | [] => 0
    | d :: ds => eisenMaxLexList d ds
  else 0

theorem isEisenLPF_eisenLPFOf {α : EisenInt} (h2 : 2 ≤ eisenNormSq α) : IsEisenLPF (eisenLPFOf α) α := by
  have hα_ne : α ≠ 0 := (eisenNormSq_pos_iff α).mp (by linarith)
  obtain ⟨π₀, hπ₀⟩ := exists_isEisenLPF h2
  have hne : eisenBoxDivisorList α ≠ [] := fun hemp => by
    have hm := (mem_eisenBoxDivisorList_iff hα_ne).mpr ⟨hπ₀.1, hπ₀.2.1⟩; rw [hemp] at hm; simp at hm
  unfold eisenLPFOf; rw [ite_eq_left h2]
  cases hlst : eisenBoxDivisorList α with
  | nil => exact absurd hlst hne
  | cons d ds =>
    dsimp only; obtain ⟨hm, hall⟩ := eisenMinLexList_spec ds d
    obtain ⟨hpr, hdvd⟩ := (mem_eisenBoxDivisorList_iff hα_ne).mp (hlst ▸ hm)
    exact ⟨hpr, hdvd, fun q hq hqd => hall q (hlst ▸ (mem_eisenBoxDivisorList_iff hα_ne).mpr ⟨hq, hqd⟩)⟩

theorem isEisenGPF_eisenGPFOf {α : EisenInt} (h2 : 2 ≤ eisenNormSq α) : IsEisenGPF (eisenGPFOf α) α := by
  have hα_ne : α ≠ 0 := (eisenNormSq_pos_iff α).mp (by linarith)
  obtain ⟨π₀, hπ₀⟩ := exists_isEisenGPF h2
  have hne : eisenBoxDivisorList α ≠ [] := fun hemp => by
    have hm := (mem_eisenBoxDivisorList_iff hα_ne).mpr ⟨hπ₀.1, hπ₀.2.1⟩; rw [hemp] at hm; simp at hm
  unfold eisenGPFOf; rw [ite_eq_left h2]
  cases hlst : eisenBoxDivisorList α with
  | nil => exact absurd hlst hne
  | cons d ds =>
    dsimp only; obtain ⟨hm, hall⟩ := eisenMaxLexList_spec ds d
    obtain ⟨hpr, hdvd⟩ := (mem_eisenBoxDivisorList_iff hα_ne).mp (hlst ▸ hm)
    exact ⟨hpr, hdvd, fun q hq hqd => hall q (hlst ▸ (mem_eisenBoxDivisorList_iff hα_ne).mpr ⟨hq, hqd⟩)⟩

private lemma eisenPrimaryPrime_normSq_three_or_ge_four {π : EisenInt} (hπ : isEisenPrimaryPrime π) :
    π = ⟨2, 1⟩ ∨ 4 ≤ eisenNormSq π := by
  refine (lt_or_ge (eisenNormSq π) 4).elim (fun hlt => Or.inl ?_) Or.inr
  have h4 : (2 * π.re - π.om) ^ 2 + 3 * π.om ^ 2 = 4 * eisenNormSq π := by unfold eisenNormSq; ring
  have hne2 : eisenNormSq π ≠ 2 := fun h2 => by
    rw [h2] at h4
    have hmod : ((2 * π.re - π.om) ^ 2) % 3 = 2 := by
      rw [show (2 * π.re - π.om) ^ 2 = 8 + (-(π.om ^ 2)) * 3 by linarith, Int.add_mul_emod_self_right]; norm_num
    set r := (2 * π.re - π.om) % 3
    have hsq_mod : (r * r) % 3 = 2 := by dsimp only [r]; rw [← Int.mul_emod, ← pow_two]; exact hmod
    have hr0 := Int.emod_nonneg (2 * π.re - π.om) (by norm_num : (3 : ℤ) ≠ 0)
    have hr3 := Int.emod_lt_of_pos (2 * π.re - π.om) (by norm_num : (0 : ℤ) < 3)
    rcases eq_or_lt_of_le hr0 with h0 | hp; · rw [show r = 0 from h0.symm] at hsq_mod; norm_num at hsq_mod
    · rcases eq_or_lt_of_le (Int.add_one_le_of_lt hp) with h1 | hg1; · rw [show r = 1 by linarith] at hsq_mod; norm_num at hsq_mod
      · rw [show r = 2 by linarith [Int.add_one_le_of_lt hg1]] at hsq_mod; norm_num at hsq_mod
  have hge3 : 3 ≤ eisenNormSq π := (lt_or_gt_of_ne hne2).elim (fun h => absurd h (not_lt.mpr hπ.2.1)) Int.add_one_le_of_lt
  have h3 : eisenNormSq π = 3 := by linarith [hge3, hlt]
  rw [h3] at h4
  have hom_le : π.om ≤ 1 := by by_contra hgt; have h2 : 2 ≤ π.om := Int.add_one_le_of_lt (lt_of_not_ge hgt); have hlin : 4 ≤ 2 * π.re - π.om := (by linarith [Int.add_one_le_of_lt hπ.1.1]); nlinarith
  rcases eq_or_lt_of_le hπ.1.2 with hom0 | hom_pos
  · exfalso; rw [← hom0] at h4; norm_num at h4; unfold eisenNormSq at h3; rw [← hom0] at h3
    have hre1 : 1 ≤ π.re := by linarith [hπ.1.1, hom0]
    have hre2 : π.re ≤ 2 := by nlinarith
    rcases eq_or_lt_of_le hre1 with h1 | hg1
    · rw [← h1] at h3; norm_num at h3
    · rw [show π.re = 2 by linarith [Int.add_one_le_of_lt hg1]] at h3; norm_num at h3
  · have hom1 : π.om = 1 := le_antisymm hom_le (Int.add_one_le_of_lt hom_pos)
    rw [hom1] at h4
    have hre2 : 2 ≤ π.re := Int.add_one_le_of_lt (hom1 ▸ hπ.1.1)
    have hre_eq : π.re = 2 := by by_contra hne; have h3' : 3 ≤ π.re := Int.add_one_le_of_lt (lt_of_le_of_ne hre2 (Ne.symm hne)); nlinarith
    exact EisenInt.ext hre_eq hom1

@[reducible] def isEisenLPFDecProp (π α : EisenInt) : Prop :=
  if 2 ≤ eisenNormSq α then isEisenPrimaryPrime π ∧ π ∣ α ∧ ∀ q ∈ eisenBoxDivisorList α, eisenLexLE π q
  else if α = 0 then π = ⟨2, 1⟩ else False

theorem isEisenLPF_iff_decProp (π α : EisenInt) : IsEisenLPF π α ↔ isEisenLPFDecProp π α := by
  have hp21 : isEisenPrimaryPrime ⟨2, 1⟩ := by
    rw [eisenPrime_iff_squareCutoff ⟨by norm_num, by norm_num⟩ (by unfold eisenNormSq; norm_num)]
    intro δ _ hδ2 hsq _; unfold eisenNormSq at hδ2 hsq; norm_num at hsq; nlinarith
  unfold isEisenLPFDecProp
  by_cases h2 : 2 ≤ eisenNormSq α
  · have hα_ne : α ≠ 0 := (eisenNormSq_pos_iff α).mp (by linarith)
    rw [ite_eq_left h2]; constructor
    · intro h; exact ⟨h.1, h.2.1, fun q hqm => h.2.2 q ((mem_eisenBoxDivisorList_iff hα_ne).mp hqm).1 ((mem_eisenBoxDivisorList_iff hα_ne).mp hqm).2⟩
    · rintro ⟨hpr, hdvd, hmin⟩; exact ⟨hpr, hdvd, fun q hq hqd => hmin q ((mem_eisenBoxDivisorList_iff hα_ne).mpr ⟨hq, hqd⟩)⟩
  · rw [ite_eq_right h2]; by_cases h0 : α = 0
    · rw [ite_eq_left h0]; subst h0; constructor
      · intro hlpf
        have hle : eisenNormSq π ≤ 3 := by
          have h := eisenLexLE_norm_le (hlpf.2.2 ⟨2, 1⟩ hp21 (dvd_zero _))
          unfold eisenNormSq at h ⊢; linarith
        rcases eisenPrimaryPrime_normSq_three_or_ge_four hlpf.1 with rfl | hge4
        · rfl
        · unfold eisenNormSq at hle hge4; linarith
      · rintro rfl; refine ⟨hp21, dvd_zero _, fun q hq _ => ?_⟩
        rcases eisenPrimaryPrime_normSq_three_or_ge_four hq with rfl | hge4
        · exact Or.inr rfl
        · exact Or.inl (Or.inl (by unfold eisenNormSq at hge4 ⊢; norm_num; linarith))
    · rw [ite_eq_right h0]; constructor
      · intro hlpf; have hle := eisenNormSq_le_of_dvd h0 hlpf.2.1; linarith [hlpf.1.2.1]
      · intro hf; exact False.elim hf

instance instDecidableRelIsEisenLPF : DecidableRel IsEisenLPF := fun π α =>
  decidable_of_iff (isEisenLPFDecProp π α) (isEisenLPF_iff_decProp π α).symm

theorem eisenLPF_square_cutoff {α π cof : EisenInt} (hαS : eisenInPrimaryS6 α) (h2 : 2 ≤ eisenNormSq α)
    (hnp : ¬ isEisenPrimaryPrime α) (hlpf : IsEisenLPF π α) (hfac : α = π * cof) :
    eisenNormSq π * eisenNormSq π ≤ eisenNormSq α ∧ ∀ π' : EisenInt, IsEisenLPF π' (eisenPrimaryPart cof) → eisenLexLE π π' := by
  have hcof_ne : cof ≠ 0 := fun h0 => (eisenNormSq_pos_iff α).mp (by linarith) (by rw [hfac, h0, mul_zero])
  have hcof2 : 2 ≤ eisenNormSq cof := by
    by_contra hlt; have hc1 : eisenNormSq cof = 1 := by linarith [(eisenNormSq_pos_iff cof).mpr hcof_ne]
    exact hnp ((by rw [hfac, eisenUnit_eq_one_of_S6 hαS hlpf.1.1 hc1 (hfac.trans (mul_comm π cof)), mul_one] : α = π) ▸ hlpf.1)
  have hdec := eisenPrimaryDecompose hcof_ne
  have hcof_ns : eisenNormSq (eisenPrimaryPart cof) = eisenNormSq cof := by have h := congrArg eisenNormSq hdec.2.2; rw [eisenNormSq_mul, hdec.1, one_mul] at h; exact h
  obtain ⟨π', hπ'_lpf⟩ := exists_isEisenLPF (hcof_ns ▸ hcof2)
  have hcof_d_α : eisenPrimaryPart cof ∣ α := ⟨eisenPrimaryUnit cof * π, by rw [hfac]; (conv_lhs => rw [← hdec.2.2]); ring⟩
  have hcof_ne' : eisenPrimaryPart cof ≠ 0 := fun h0 => by have h := hdec.2.1.1; rw [h0] at h; simp at h
  have hπ_le_cof : eisenNormSq π ≤ eisenNormSq cof :=
    (eisenLexLE_norm_le (hlpf.2.2 π' hπ'_lpf.1 (dvd_trans hπ'_lpf.2.1 hcof_d_α))).trans (hcof_ns ▸ eisenNormSq_le_of_dvd hcof_ne' hπ'_lpf.2.1)
  exact ⟨by rw [hfac, eisenNormSq_mul]; nlinarith [hlpf.1.2.1], fun π'' hπ'' => hlpf.2.2 π'' hπ''.1 (dvd_trans hπ''.2.1 hcof_d_α)⟩

theorem eisenAnchoredVoronoi_firstOwner_partition (A : EisenInt) (C P_act : Finset EisenInt)
    (hC_comp : ∀ α ∈ C, 2 ≤ eisenNormSq α ∧ ¬ isEisenPrimaryPrime α ∧ ∀ π, isEisenPrimaryPrime π → π ∣ A → ¬ (π ∣ α))
    (hP_cov : ∀ α ∈ C, ∃ π ∈ P_act, IsEisenLPF π α) :
    C.card = ∑ π ∈ P_act, (C.filter (fun α => IsEisenLPF π α)).card ∧
    (∀ π₁ π₂ : EisenInt, π₁ ≠ π₂ → Disjoint (C.filter (fun α => IsEisenLPF π₁ α)) (C.filter (fun α => IsEisenLPF π₂ α))) ∧
    (∀ π ∈ P_act, (C.filter (fun α => IsEisenLPF π α)).Nonempty → ¬ (π ∣ A)) := by
  have hdisj : (P_act : Set EisenInt).PairwiseDisjoint (fun π => C.filter (fun α => IsEisenLPF π α)) :=
    fun _ _ _ _ hne => Finset.disjoint_filter.mpr fun _ _ h1 h2 => hne (isEisenLPF_unique h1 h2)
  have huni : P_act.biUnion (fun π => C.filter (fun α => IsEisenLPF π α)) = C := by
    ext α; simp only [Finset.mem_biUnion, Finset.mem_filter]; exact ⟨fun ⟨_, _, hαC, _⟩ => hαC, fun hαC => by obtain ⟨π, hπP, hπ⟩ := hP_cov α hαC; exact ⟨π, hπP, hαC, hπ⟩⟩
  refine ⟨by conv_lhs => rw [← huni, Finset.card_biUnion hdisj],
    fun _ _ hne => Finset.disjoint_filter.mpr fun _ _ h1 h2 => hne (isEisenLPF_unique h1 h2), fun π _ ⟨α, hα⟩ => ?_⟩
  obtain ⟨hαC, hπ_lpf⟩ := Finset.mem_filter.mp hα; exact fun hdA => (hC_comp α hαC).2.2 π hπ_lpf.1 hdA hπ_lpf.2.1

-- SECTION 2: DYADIC FILTER-BEFORE-BUCKET LAW (`PVEN-GUARD-E1`)
private lemma int_mod2_cases (x : ℤ) : x % 2 = 0 ∨ x % 2 = 1 := by
  have h0 := Int.emod_nonneg x (by norm_num : (2 : ℤ) ≠ 0); have h1 := Int.emod_lt_of_pos x (by norm_num : (0 : ℤ) < 2)
  rcases lt_or_eq_of_le h0 with hgt | heq; · exact Or.inr (le_antisymm (by linarith) (Int.add_one_le_of_lt hgt))
  · exact Or.inl heq.symm
private lemma int_sq_mod4 (x : ℤ) : (x % 2 = 0 → (x * x) % 4 = 0) ∧ (x % 2 = 1 → (x * x) % 4 = 1) := by
  have hdm := Int.mul_ediv_add_emod x 2; refine ⟨fun h0 => ?_, fun h1 => ?_⟩
  · have hx : x * x = 4 * ((x / 2) * (x / 2)) := by linear_combination (x + 2 * (x / 2)) * (by linarith : x - 2 * (x / 2) = 0)
    rw [hx, Int.mul_emod_right]
  · have hx : x * x = 4 * ((x / 2) * (x / 2) + (x / 2)) + 1 := by linear_combination (x + 2 * (x / 2) + 1) * (by linarith : x - (2 * (x / 2) + 1) = 0)
    rw [hx, add_comm, Int.add_mul_emod_self_left]; norm_num
private lemma bPulseEisen_eq_zero_iff_not_dvd {π α : EisenInt} (hπ : π ≠ 0) : bPulseEisen π α = 0 ↔ ¬ (π ∣ α) := by
  have hn := (eisenNormSq_pos_iff π).mpr hπ; rw [← bPulseEisen_eq_one_iff_dvd hπ]
  rcases bPulseℤ_eq_zero_or_one hn (m := (α * eisenConj π).re) with ha | ha <;> rcases bPulseℤ_eq_zero_or_one hn (m := (α * eisenConj π).om) with hb | hb <;>
    (rw [bPulseEisen, ha, hb]; norm_num)

theorem gauss_oddNorm_preFilter_classes_and_mod4 (z : GaussInt) :
    (bPulseGauss ⟨1, 1⟩ z = 0 ↔ ¬ ((⟨1, 1⟩ : GaussInt) ∣ z)) ∧
    (¬ ((⟨1, 1⟩ : GaussInt) ∣ z) ↔ (z.re % 2 = 1 ∧ z.im % 2 = 0) ∨ (z.re % 2 = 0 ∧ z.im % 2 = 1)) ∧
    (¬ ((⟨1, 1⟩ : GaussInt) ∣ z) → gaussNormSq z % 2 = 1 ∧ gaussNormSq z % 4 = 1) := by
  have h11 : (⟨1, 1⟩ : GaussInt) ≠ 0 := fun h => by have := congrArg GaussInt.re h; norm_num at this
  have hiff : ¬ ((⟨1, 1⟩ : GaussInt) ∣ z) ↔ (z.re % 2 = 1 ∧ z.im % 2 = 0) ∨ (z.re % 2 = 0 ∧ z.im % 2 = 1) := by
    rw [← bPulseGauss_eq_one_iff_dvd h11, bPulseGauss_ramified_iff_even]
    rcases int_mod2_cases z.re with hr | hr <;> rcases int_mod2_cases z.im with hi | hi <;> simp [Int.add_emod, hr, hi]
  refine ⟨bPulseGauss_eq_zero_iff_not_dvd h11, hiff, fun hnd => ?_⟩
  rcases hiff.mp hnd with ⟨hr, hi⟩ | ⟨hr, hi⟩
  · have hm4 : gaussNormSq z % 4 = 1 := by unfold gaussNormSq; rw [Int.add_emod, (int_sq_mod4 z.re).2 hr, (int_sq_mod4 z.im).1 hi]; norm_num
    have hm2 := Int.emod_emod_of_dvd (gaussNormSq z) (by norm_num : (2 : ℤ) ∣ 4); rw [hm4] at hm2; exact ⟨by norm_num at hm2; exact hm2.symm, hm4⟩
  · have hm4 : gaussNormSq z % 4 = 1 := by unfold gaussNormSq; rw [Int.add_emod, (int_sq_mod4 z.re).1 hr, (int_sq_mod4 z.im).2 hi]; norm_num
    have hm2 := Int.emod_emod_of_dvd (gaussNormSq z) (by norm_num : (2 : ℤ) ∣ 4); rw [hm4] at hm2; exact ⟨by norm_num at hm2; exact hm2.symm, hm4⟩

theorem eisen_oddNorm_preFilter_classes (z : EisenInt) :
    (bPulseEisen ⟨2, 0⟩ z = 0 ↔ ¬ ((⟨2, 0⟩ : EisenInt) ∣ z)) ∧
    (¬ ((⟨2, 0⟩ : EisenInt) ∣ z) ↔ (z.re % 2 = 1 ∧ z.om % 2 = 0) ∨ (z.re % 2 = 0 ∧ z.om % 2 = 1) ∨ (z.re % 2 = 1 ∧ z.om % 2 = 1)) ∧
    (¬ ((⟨2, 0⟩ : EisenInt) ∣ z) ↔ eisenNormSq z % 2 = 1) := by
  have h20 : (⟨2, 0⟩ : EisenInt) ≠ 0 := fun h => by have := congrArg EisenInt.re h; norm_num at this
  have hdvd2 : (⟨2, 0⟩ : EisenInt) ∣ z ↔ z.re % 2 = 0 ∧ z.om % 2 = 0 := ⟨fun ⟨⟨u, v⟩, hq⟩ => by
    have hr := congrArg EisenInt.re hq; have ho := congrArg EisenInt.om hq; simp at hr ho; exact ⟨Int.emod_eq_zero_of_dvd ⟨u, hr⟩, Int.emod_eq_zero_of_dvd ⟨v, ho⟩⟩,
    fun ⟨hr, ho⟩ => by obtain ⟨u, hu⟩ := Int.dvd_of_emod_eq_zero hr; obtain ⟨v, hv⟩ := Int.dvd_of_emod_eq_zero ho; exact ⟨⟨u, v⟩, EisenInt.ext (by simp [hu]) (by simp [hv])⟩⟩
  have hpar : ¬ ((⟨2, 0⟩ : EisenInt) ∣ z) ↔ (z.re % 2 = 1 ∧ z.om % 2 = 0) ∨ (z.re % 2 = 0 ∧ z.om % 2 = 1) ∨ (z.re % 2 = 1 ∧ z.om % 2 = 1) := by
    rw [hdvd2]; rcases int_mod2_cases z.re with hr | hr <;> rcases int_mod2_cases z.om with ho | ho <;> simp [hr, ho]
  refine ⟨bPulseEisen_eq_zero_iff_not_dvd h20, hpar, ?_⟩; rw [hpar]
  have hns : eisenNormSq z % 2 = ((z.re % 2) * (z.re % 2) - (z.re % 2) * (z.om % 2) + (z.om % 2) * (z.om % 2)) % 2 := by
    unfold eisenNormSq; rw [Int.add_emod, Int.sub_emod, Int.mul_emod z.re z.re, Int.mul_emod z.re z.om, Int.mul_emod z.om z.om, ← Int.sub_emod, ← Int.add_emod]
  rcases int_mod2_cases z.re with hr | hr <;> rcases int_mod2_cases z.om with ho | ho <;> simp [hr, ho, hns]

def d23MemIdeal (x y : ℤ) (I : IdealHNF 23) : Prop := (I.c : ℤ) ∣ y ∧ (I.a : ℤ) ∣ (x - (I.b : ℤ) * (y / (I.c : ℤ)))
def d23IdealContained (I P : IdealHNF 23) : Prop := ∀ x y : ℤ, d23MemIdeal x y I → d23MemIdeal x y P

theorem d23_dyadic_split_ideal_screen :
    IsValidIdealHNF 23 ⟨2, 0, 1⟩ ∧ IsValidIdealHNF 23 ⟨2, 1, 1⟩ ∧ IsValidIdealHNF 23 ⟨2, 0, 2⟩ ∧
    (⟨2, 0, 1⟩ : IdealHNF 23) ≠ ⟨2, 1, 1⟩ ∧ idealMul (⟨2, 0, 1⟩ : IdealHNF 23) ⟨2, 1, 1⟩ = ⟨2, 0, 2⟩ ∧
    d23IdealContained ⟨2, 0, 2⟩ ⟨2, 0, 1⟩ ∧ d23IdealContained ⟨2, 0, 2⟩ ⟨2, 1, 1⟩ ∧
    ¬ d23IdealContained ⟨2, 1, 1⟩ ⟨2, 0, 1⟩ ∧ ¬ d23IdealContained ⟨2, 0, 1⟩ ⟨2, 1, 1⟩ ∧
    ∀ I : IdealHNF 23, IsValidIdealHNF 23 I → idealNorm I % 2 = 1 → ¬ d23IdealContained I ⟨2, 0, 1⟩ ∧ ¬ d23IdealContained I ⟨2, 1, 1⟩ := by
  have hm := d23_valid_prime_ideals_and_exact_mul
  have h202 : IsValidIdealHNF 23 ⟨2, 0, 2⟩ := by simp only [IsValidIdealHNF, show (23 : ℕ) % 4 = 3 by norm_num, ↓reduceIte]; exact ⟨by norm_num, ⟨1, by norm_num⟩, ⟨0, by norm_num⟩, by norm_num, ⟨6, by norm_num⟩⟩
  have hsub1 : d23IdealContained ⟨2, 0, 2⟩ ⟨2, 0, 1⟩ := fun _ y ⟨_, ⟨k, hk⟩⟩ => ⟨one_dvd y, ⟨k, by simpa [d23MemIdeal] using hk⟩⟩
  have hsub2 : d23IdealContained ⟨2, 0, 2⟩ ⟨2, 1, 1⟩ := fun x y ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ =>
    ⟨one_dvd y, ⟨v - u, by simp only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, Int.ediv_one, zero_mul, sub_zero, one_mul] at hv ⊢; linear_combination hv - hu⟩⟩
  have hn12 : ¬ d23IdealContained ⟨2, 1, 1⟩ ⟨2, 0, 1⟩ := fun h => by
    obtain ⟨k, hk⟩ := (h 1 1 ⟨one_dvd 1, ⟨0, by norm_num⟩⟩).2; simp only [Nat.cast_ofNat, Nat.cast_zero, zero_mul, sub_zero] at hk; have := Int.emod_eq_zero_of_dvd ⟨k, hk⟩; norm_num at this
  have hn21 : ¬ d23IdealContained ⟨2, 0, 1⟩ ⟨2, 1, 1⟩ := fun h => by
    obtain ⟨k, hk⟩ := (h 0 1 ⟨one_dvd 1, ⟨0, by norm_num⟩⟩).2; simp only [Nat.cast_ofNat, Nat.cast_one, Int.ediv_one, one_mul] at hk
    have : ((-1 : ℤ) % 2) = 0 := Int.emod_eq_zero_of_dvd ⟨k, by linarith⟩; norm_num at this
  refine ⟨hm.1.1, hm.1.2.1, h202, (fun h => by cases h), hm.2.1, hsub1, hsub2, hn12, hn21, fun I _ hodd => ?_⟩
  have ha_odd : I.a % 2 = 1 := (Nat.mod_two_eq_zero_or_one I.a).elim
    (fun ha0 => by unfold idealNorm at hodd; rw [Nat.mul_mod, ha0, zero_mul, Nat.zero_mod] at hodd; norm_num at hodd) id
  have hI_mem : d23MemIdeal (I.a : ℤ) 0 I := ⟨dvd_zero _, ⟨1, by simp⟩⟩
  have hna : ¬ ((2 : ℤ) ∣ (I.a : ℤ)) := fun ⟨k, hk⟩ => by
    have hm2 : ((I.a % 2 : ℕ) : ℤ) = 0 := by simpa using Int.emod_eq_zero_of_dvd ⟨k, hk⟩
    rw [ha_odd] at hm2; norm_num at hm2
  exact ⟨fun h => hna (by simpa [d23MemIdeal] using (h _ _ hI_mem).2), fun h => hna (by simpa [d23MemIdeal] using (h _ _ hI_mem).2)⟩

private lemma eisenPrime_of_normSq_prime {π : EisenInt} (hS : eisenInPrimaryS6 π) {p : ℕ} (hp : Nat.Prime p) (hns : eisenNormSq π = (p : ℤ)) : isEisenPrimaryPrime π := by
  rw [eisenPrime_iff_squareCutoff hS (by rw [hns]; exact_mod_cast hp.two_le)]; intro δ _ hδ2 hsq ⟨γ, hγ⟩
  have hmul : (p : ℤ) = eisenNormSq δ * eisenNormSq γ := by rw [← hns, hγ, eisenNormSq_mul]
  rcases hp.eq_one_or_self_of_dvd _ ⟨(eisenNormSq γ).toNat, by rw [← Int.ofNat_inj, Nat.cast_mul, Int.toNat_of_nonneg (eisenNormSq_nonneg δ), Int.toNat_of_nonneg (eisenNormSq_nonneg γ), ← hmul]⟩ with h1 | hp_eq
  · linarith [show eisenNormSq δ = 1 by rw [← Int.toNat_of_nonneg (eisenNormSq_nonneg δ), h1]; rfl]
  · have hδ_eq : eisenNormSq δ = (p : ℤ) := by rw [← Int.toNat_of_nonneg (eisenNormSq_nonneg δ), hp_eq]
    have hp2 : (2 : ℤ) ≤ (p : ℤ) := (by exact_mod_cast hp.two_le); rw [hns, hδ_eq] at hsq; nlinarith

theorem pven_guard_e1_eisenstein_dyadic_priority :
    (⟨4, 2⟩ : EisenInt) = ⟨2, 0⟩ * ⟨2, 1⟩ ∧ eisenNormSq ⟨4, 2⟩ = 12 ∧ eisenNormSq ⟨2, 1⟩ = 3 ∧ eisenNormSq ⟨2, 0⟩ = 4 ∧ eisenNormSq ⟨4, 2⟩ < eisenNormSq ⟨2, 0⟩ ^ 2 ∧
    isEisenPrimaryPrime ⟨2, 1⟩ ∧ isEisenPrimaryPrime ⟨2, 0⟩ ∧ IsEisenLPF ⟨2, 1⟩ ⟨4, 2⟩ ∧ IsEisenGPF ⟨2, 0⟩ ⟨4, 2⟩ ∧ ¬ IsEisenLPF ⟨2, 0⟩ ⟨4, 2⟩ ∧ bPulseEisen ⟨2, 0⟩ ⟨4, 2⟩ = 1 := by
  have hp21 : isEisenPrimaryPrime ⟨2, 1⟩ := eisenPrime_of_normSq_prime ⟨by norm_num, by norm_num⟩ (p := 3) (by norm_num) (by norm_num [eisenNormSq])
  have hp20 : isEisenPrimaryPrime ⟨2, 0⟩ := by
    rw [eisenPrime_iff_squareCutoff ⟨by norm_num, by norm_num⟩ (by norm_num [eisenNormSq])]; intro δ _ hδ2 hsq _
    have h4 : eisenNormSq δ = 2 := le_antisymm (by nlinarith [show (eisenNormSq δ) ^ 2 ≤ 4 by simpa [eisenNormSq, pow_two] using hsq]) hδ2
    have hmod : ((2 * δ.re - δ.om) ^ 2) % 3 = 2 := by
      rw [show (2 * δ.re - δ.om) ^ 2 = 8 + (-(δ.om ^ 2)) * 3 by unfold eisenNormSq at h4; linarith, Int.add_mul_emod_self_right]; norm_num
    have hsq_mod : (((2 * δ.re - δ.om) % 3) * ((2 * δ.re - δ.om) % 3)) % 3 = 2 := by rw [← Int.mul_emod, ← pow_two]; exact hmod
    have hr0 := Int.emod_nonneg (2 * δ.re - δ.om) (by norm_num : (3 : ℤ) ≠ 0); have hr3 := Int.emod_lt_of_pos (2 * δ.re - δ.om) (by norm_num : (0 : ℤ) < 3)
    rcases eq_or_lt_of_le hr0 with h0 | hp; · rw [← h0] at hsq_mod; norm_num at hsq_mod
    · rcases eq_or_lt_of_le (Int.add_one_le_of_lt hp) with h1 | hg1; · rw [← h1] at hsq_mod; norm_num at hsq_mod
      · rw [show (2 * δ.re - δ.om) % 3 = 2 by linarith [Int.add_one_le_of_lt hg1]] at hsq_mod; norm_num at hsq_mod
  have hmul : (⟨4, 2⟩ : EisenInt) = ⟨2, 0⟩ * ⟨2, 1⟩ := by ext <;> norm_num
  have hlt : eisenLexLT ⟨2, 1⟩ ⟨2, 0⟩ := Or.inl (by norm_num [eisenNormSq])
  have hlpf : IsEisenLPF ⟨2, 1⟩ ⟨4, 2⟩ := ⟨hp21, ⟨⟨2, 0⟩, by rw [hmul, mul_comm]⟩, fun q hq hq42 => by
    rw [hmul] at hq42; exact (isEisenPrimaryPrime_dvd_mul hq hq42).elim (fun h => by rw [hp20.2.2 q hq.1 hq.2.1 h]; exact Or.inl hlt) (fun h => by rw [hp21.2.2 q hq.1 hq.2.1 h]; exact Or.inr rfl)⟩
  have hgpf : IsEisenGPF ⟨2, 0⟩ ⟨4, 2⟩ := ⟨hp20, ⟨⟨2, 1⟩, hmul⟩, fun q hq hq42 => by
    rw [hmul] at hq42; exact (isEisenPrimaryPrime_dvd_mul hq hq42).elim (fun h => by rw [hp20.2.2 q hq.1 hq.2.1 h]; exact Or.inr rfl) (fun h => by rw [hp21.2.2 q hq.1 hq.2.1 h]; exact Or.inl hlt)⟩
  exact ⟨hmul, by norm_num [eisenNormSq], by norm_num [eisenNormSq], by norm_num [eisenNormSq], by norm_num [eisenNormSq], hp21, hp20, hlpf, hgpf,
    fun h => by have heq := isEisenLPF_unique h hlpf; have := congrArg EisenInt.om heq; norm_num at this,
    (bPulseEisen_eq_one_iff_dvd (fun h => by have := congrArg EisenInt.re h; norm_num at this)).mpr ⟨⟨2, 1⟩, hmul⟩⟩

-- SECTION 3: WINDOW-DERIVED `IG-LPF-5` & CONJUGATION TIE-FLIP (`PVEN-GUARD-CONJ`)
theorem gaussWindow_derived_firstOwner_partition (A : GaussInt) (U : ℕ) (C P_act : Finset GaussInt)
    (hC_win : ∀ α ∈ C, gaussInPrimaryQ1 α ∧ 2 ≤ gaussNormSq α ∧ gaussNormSq α ≤ (U : ℤ) ∧ ¬ isGaussPrimaryPrime α ∧ GaussCoprime α A)
    (hP_sq : ∀ π : GaussInt, isGaussPrimaryPrime π → gaussNormSq π * gaussNormSq π ≤ (U : ℤ) → ¬ (π ∣ A) → π ∈ P_act) :
    C.card = ∑ π ∈ P_act, (C.filter (fun α => IsGaussLPF π α)).card ∧
    (∀ π₁ π₂ : GaussInt, π₁ ≠ π₂ → Disjoint (C.filter (fun α => IsGaussLPF π₁ α)) (C.filter (fun α => IsGaussLPF π₂ α))) ∧
    (∀ π ∈ P_act, (C.filter (fun α => IsGaussLPF π α)).Nonempty → ¬ (π ∣ A)) :=
  gaussAnchoredVoronoi_firstOwner_partition A C P_act
    (fun α hα => let ⟨_, h2, _, hnp, hcop⟩ := hC_win α hα; ⟨h2, hnp, fun π hπ hdA hdα => by linarith [hcop π hdα hdA, hπ.2.1]⟩)
    (fun α hα => by
      obtain ⟨hQ, h2, hU, hnp, hcop⟩ := hC_win α hα; obtain ⟨π, hlpf⟩ := exists_isGaussLPF h2
      obtain ⟨cof, hfac⟩ := hlpf.2.1; obtain ⟨hsq, _⟩ := gaussLPF_square_cutoff hQ h2 hnp hlpf hfac
      exact ⟨π, hP_sq π hlpf.1 (hsq.trans hU) (fun hdA => by linarith [hcop π hlpf.2.1 hdA, hlpf.1.2.1]), hlpf⟩)

def gaussNormConj (z : GaussInt) : GaussInt := gaussPrimaryPart (gaussConj z)
def eisenNormConj (z : EisenInt) : EisenInt := eisenPrimaryPart (eisenConj z)

private lemma gaussNormSq_conj (z : GaussInt) : gaussNormSq (gaussConj z) = gaussNormSq z := by unfold gaussNormSq gaussConj; ring
private lemma gaussConj_eq_zero_iff (z : GaussInt) : gaussConj z = 0 ↔ z = 0 :=
  ⟨fun h => by rw [← gaussConj_involutive z, h]; ext <;> simp [gaussConj], fun h => by rw [h]; ext <;> simp [gaussConj]⟩
private lemma gaussUnit_eq_one_of_Q1' {u x y : GaussInt} (hx : gaussInPrimaryQ1 x) (hy : gaussInPrimaryQ1 y) (hu : gaussNormSq u = 1) (heq : x = u * y) : u = 1 := by
  rcases (gaussNormSq_eq_one_iff u).mp hu with rfl | rfl | rfl | rfl <;> first | rfl | (exfalso; have := hx.1; rw [heq] at this; simp [gaussI] at this; linarith [hy.1, hy.2]) | (exfalso; have := hx.2; rw [heq] at this; simp [gaussI] at this; linarith [hy.1])
private lemma gaussConj_unit_mul_self {u : GaussInt} (hu : gaussNormSq u = 1) : u * gaussConj u = 1 := by
  rcases (gaussNormSq_eq_one_iff u).mp hu with rfl | rfl | rfl | rfl <;> ext <;> simp [gaussConj, gaussI]
private lemma gaussConj_pow (q : GaussInt) : ∀ e : ℕ, gaussConj (q ^ e) = gaussConj q ^ e
  | 0 => by ext <;> simp [gaussConj]
  | e + 1 => by rw [pow_succ, gaussConj_mul, gaussConj_pow q e, pow_succ]

private lemma gaussNormConj_involutive_on_Q1 {z : GaussInt} (hz : gaussInPrimaryQ1 z) : gaussNormConj (gaussNormConj z) = z := by
  have hz_ne : z ≠ 0 := fun h0 => by have := hz.1; rw [h0] at this; simp at this
  have h1 := gaussPrimaryDecompose ((gaussConj_eq_zero_iff z).not.mpr hz_ne)
  have h1p : gaussPrimaryUnit (gaussConj z) * gaussNormConj z = gaussConj z := h1.2.2
  have h2 := gaussPrimaryDecompose ((gaussConj_eq_zero_iff (gaussNormConj z)).not.mpr fun h0 => by have := h1.2.1.1; change (gaussNormConj z).re > 0 at this; rw [h0] at this; simp at this)
  have h2p : gaussPrimaryUnit (gaussConj (gaussNormConj z)) * gaussNormConj (gaussNormConj z) = gaussConj (gaussNormConj z) := h2.2.2
  have hconj_eq : z = (gaussConj (gaussPrimaryUnit (gaussConj z)) * gaussPrimaryUnit (gaussConj (gaussNormConj z))) * gaussNormConj (gaussNormConj z) := by
    calc z = gaussConj (gaussConj z) := (gaussConj_involutive z).symm
      _ = gaussConj (gaussPrimaryUnit (gaussConj z) * gaussNormConj z) := by rw [h1p]
      _ = gaussConj (gaussPrimaryUnit (gaussConj z)) * gaussConj (gaussNormConj z) := gaussConj_mul _ _
      _ = gaussConj (gaussPrimaryUnit (gaussConj z)) * (gaussPrimaryUnit (gaussConj (gaussNormConj z)) * gaussNormConj (gaussNormConj z)) := by rw [h2p]
      _ = _ := by ring
  rw [gaussUnit_eq_one_of_Q1' hz h2.2.1 (by rw [gaussNormSq_mul, gaussNormSq_conj, h1.1, h2.1, mul_one]) hconj_eq, one_mul] at hconj_eq; exact hconj_eq.symm
private lemma gaussNormConj_pow_dvd_iff {q α : GaussInt} (hq : q ≠ 0) (hα : α ≠ 0) (e : ℕ) : (gaussNormConj q) ^ e ∣ gaussNormConj α ↔ q ^ e ∣ α := by
  have h1 := gaussPrimaryDecompose ((gaussConj_eq_zero_iff q).not.mpr hq); have h2 := gaussPrimaryDecompose ((gaussConj_eq_zero_iff α).not.mpr hα)
  have h1p : gaussPrimaryUnit (gaussConj q) * gaussNormConj q = gaussConj q := h1.2.2
  have h2p : gaussPrimaryUnit (gaussConj α) * gaussNormConj α = gaussConj α := h2.2.2
  have huc1 := gaussConj_unit_mul_self h1.1; have huc2 := gaussConj_unit_mul_self h2.1
  constructor
  · rintro ⟨k, hk⟩
    have hc : gaussConj (q ^ e) ∣ gaussConj α := ⟨gaussConj (gaussPrimaryUnit (gaussConj q)) ^ e * gaussPrimaryUnit (gaussConj α) * k, by
      calc gaussConj α = gaussPrimaryUnit (gaussConj α) * gaussNormConj α := h2p.symm
        _ = gaussPrimaryUnit (gaussConj α) * (gaussNormConj q ^ e * k) := by rw [hk]
        _ = (gaussPrimaryUnit (gaussConj q) * gaussConj (gaussPrimaryUnit (gaussConj q))) ^ e * gaussPrimaryUnit (gaussConj α) * gaussNormConj q ^ e * k := by rw [huc1, one_pow, one_mul, mul_assoc]
        _ = (gaussPrimaryUnit (gaussConj q) * gaussNormConj q) ^ e * (gaussConj (gaussPrimaryUnit (gaussConj q)) ^ e * gaussPrimaryUnit (gaussConj α) * k) := by ring
        _ = gaussConj (q ^ e) * (gaussConj (gaussPrimaryUnit (gaussConj q)) ^ e * gaussPrimaryUnit (gaussConj α) * k) := by rw [h1p, gaussConj_pow]⟩
    rcases hc with ⟨w, hw⟩; exact ⟨gaussConj w, by rw [← gaussConj_involutive α, hw, gaussConj_mul, gaussConj_involutive]⟩
  · rintro ⟨w, hw⟩; refine ⟨gaussPrimaryUnit (gaussConj q) ^ e * gaussConj (gaussPrimaryUnit (gaussConj α)) * gaussConj w, ?_⟩
    calc gaussNormConj α = gaussConj (gaussPrimaryUnit (gaussConj α)) * gaussConj α := by rw [← one_mul (gaussNormConj α), ← huc2, mul_comm (gaussPrimaryUnit _), mul_assoc, h2p]
      _ = gaussConj (gaussPrimaryUnit (gaussConj α)) * ((gaussConj q) ^ e * gaussConj w) := by rw [hw, gaussConj_mul, gaussConj_pow]
      _ = (gaussPrimaryUnit (gaussConj q) * gaussNormConj q) ^ e * (gaussConj (gaussPrimaryUnit (gaussConj α)) * gaussConj w) := by rw [h1p]; ring
      _ = (gaussNormConj q) ^ e * _ := by rw [mul_pow]; ring
private lemma gaussNormConj_prime {q : GaussInt} (hq : isGaussPrimaryPrime q) : isGaussPrimaryPrime (gaussNormConj q) := by
  have hq_ne : q ≠ 0 := (gaussNormSq_pos_iff q).mp (by linarith [hq.2.1]); have hdec := gaussPrimaryDecompose ((gaussConj_eq_zero_iff q).not.mpr hq_ne)
  have hns : gaussNormSq (gaussNormConj q) = gaussNormSq q := by have h := congrArg gaussNormSq hdec.2.2; rw [gaussNormSq_mul, hdec.1, one_mul, gaussNormSq_conj] at h; exact h
  have hqc_ne : gaussNormConj q ≠ 0 := fun h0 => by have := hdec.2.1.1; change 0 < (gaussNormConj q).re at this; rw [h0] at this; simp at this
  refine ⟨hdec.2.1, hns ▸ hq.2.1, fun δ hδQ hδ2 hdvd => ?_⟩; have hδ_ne : δ ≠ 0 := (gaussNormSq_pos_iff δ).mp (by linarith)
  have hδc := (gaussNormConj_pow_dvd_iff hδ_ne hqc_ne 1).mpr (by simpa using hdvd)
  rw [pow_one, gaussNormConj_involutive_on_Q1 hq.1] at hδc; have hdecδ := gaussPrimaryDecompose ((gaussConj_eq_zero_iff δ).not.mpr hδ_ne)
  have hnsδ : gaussNormSq (gaussNormConj δ) = gaussNormSq δ := by have h := congrArg gaussNormSq hdecδ.2.2; rw [gaussNormSq_mul, hdecδ.1, one_mul, gaussNormSq_conj] at h; exact h
  have heq := congrArg gaussNormConj (hq.2.2 (gaussNormConj δ) hdecδ.2.1 (hnsδ ▸ hδ2) (by simpa using hδc))
  rwa [gaussNormConj_involutive_on_Q1 hδQ] at heq

theorem gauss_conjugation_support_and_owner_flip_iff {α π π' : GaussInt}
    (h2 : 2 ≤ gaussNormSq α) (hlpf : IsGaussLPF π α) (hlpf' : IsGaussLPF π' (gaussNormConj α)) :
    (∀ q : GaussInt, ∀ e : ℕ, isGaussPrimaryPrime q → (q ^ e ∣ α ↔ (gaussNormConj q) ^ e ∣ gaussNormConj α)) ∧
    (π' ≠ gaussNormConj π ↔ ∃ q : GaussInt, isGaussPrimaryPrime q ∧ q ∣ α ∧ gaussNormSq q = gaussNormSq π ∧ q ≠ π) := by
  have hα_ne : α ≠ 0 := (gaussNormSq_pos_iff α).mp (by linarith)
  have hns_nc : ∀ q : GaussInt, q ≠ 0 → gaussNormSq (gaussNormConj q) = gaussNormSq q := fun q hq => by
    have hdec := gaussPrimaryDecompose ((gaussConj_eq_zero_iff q).not.mpr hq); have h := congrArg gaussNormSq hdec.2.2; rw [gaussNormSq_mul, hdec.1, one_mul, gaussNormSq_conj] at h; exact h
  have hsup : ∀ q : GaussInt, ∀ e : ℕ, isGaussPrimaryPrime q → (q ^ e ∣ α ↔ (gaussNormConj q) ^ e ∣ gaussNormConj α) := fun q e hq =>
    (gaussNormConj_pow_dvd_iff ((gaussNormSq_pos_iff q).mp (by linarith [hq.2.1])) hα_ne e).symm
  have hπc_dvd : gaussNormConj π ∣ gaussNormConj α := by simpa using (hsup π 1 hlpf.1).mp (by simpa using hlpf.2.1)
  have hπ'c_dvd : gaussNormConj π' ∣ α := by
    have h1 := (gaussNormConj_pow_dvd_iff ((gaussNormSq_pos_iff (gaussNormConj π')).mp (by rw [hns_nc _ ((gaussNormSq_pos_iff π').mp (by linarith [hlpf'.1.2.1]))]; linarith [hlpf'.1.2.1])) hα_ne 1).mp
    rw [pow_one, pow_one, gaussNormConj_involutive_on_Q1 hlpf'.1.1] at h1; exact h1 hlpf'.2.1
  have hns_eq : gaussNormSq π' = gaussNormSq π := by
    have h1 := hlpf'.2.2 (gaussNormConj π) (gaussNormConj_prime hlpf.1) hπc_dvd; have h2' := hlpf.2.2 (gaussNormConj π') (gaussNormConj_prime hlpf'.1) hπ'c_dvd
    have hle1 : gaussNormSq π' ≤ gaussNormSq π := by have := hns_nc π ((gaussNormSq_pos_iff π).mp (by linarith [hlpf.1.2.1])); rcases h1 with (h | ⟨h, _⟩) | rfl <;> linarith
    have hle2 : gaussNormSq π ≤ gaussNormSq π' := by have := hns_nc π' ((gaussNormSq_pos_iff π').mp (by linarith [hlpf'.1.2.1])); rcases h2' with (h | ⟨h, _⟩) | rfl <;> linarith
    exact le_antisymm hle1 hle2
  refine ⟨hsup, ⟨fun hne => ⟨gaussNormConj π', gaussNormConj_prime hlpf'.1, hπ'c_dvd, (hns_nc π' ((gaussNormSq_pos_iff π').mp (by linarith [hlpf'.1.2.1]))).trans hns_eq,
    fun hq => hne (by have := congrArg gaussNormConj hq; rwa [gaussNormConj_involutive_on_Q1 hlpf'.1.1] at this)⟩, ?_⟩⟩
  rintro ⟨q, hq_pr, hq_dvd, hq_ns, hq_ne⟩
  have hre_lt : π.re < q.re := by
    rcases (hlpf.2.2 q hq_pr hq_dvd).resolve_right (Ne.symm hq_ne) with hlt | ⟨_, h | ⟨hr, _⟩⟩
    · exfalso; linarith
    · exact h
    · exfalso; have : π.im * π.im = q.im * q.im := by unfold gaussNormSq at hq_ns; rw [hr] at hq_ns; linarith
      exact hq_ne (GaussInt.ext hr.symm (by nlinarith [hlpf.1.1.2, hq_pr.1.2] : π.im = q.im).symm)
  have him_lt : q.im < π.im := by unfold gaussNormSq at hq_ns; nlinarith [hlpf.1.1.1, hlpf.1.1.2, hq_pr.1.1, hq_pr.1.2]
  have hq_im_pos : 0 < q.im := lt_of_le_of_ne hq_pr.1.2 fun h0 => by
    have hqq : q * q = π * gaussConj π := GaussInt.ext
      (by simp only [gauss_mul_re, gaussConj, gaussNormSq] at hq_ns ⊢; rw [← h0]; rw [← h0] at hq_ns; linarith)
      (by simp [gaussConj, ← h0]; ring)
    exact hq_ne (hq_pr.2.2 π hlpf.1.1 hlpf.1.2.1 ((isGaussPrimaryPrime_dvd_mul hlpf.1 ⟨gaussConj π, hqq⟩).elim id id)).symm
  have hnc_pos : ∀ z : GaussInt, 0 < z.re → 0 < z.im → gaussNormConj z = ⟨z.im, z.re⟩ := fun z _ _ => by
    unfold gaussNormConj gaussPrimaryPart gaussPrimaryUnit gaussConj
    rw [ite_eq_right (fun h => by linarith [h.1, h.2]), ite_eq_right (fun h => by linarith [h.1, h.2]), ite_eq_right (fun h => by linarith [h.1, h.2])]
    ext <;> simp [gaussI]
  have hlt_nc : gaussLexLT (gaussNormConj q) (gaussNormConj π) := by
    rw [hnc_pos q hq_pr.1.1 hq_im_pos, hnc_pos π hlpf.1.1.1 (lt_trans hq_im_pos him_lt)]; exact Or.inr ⟨by unfold gaussNormSq; unfold gaussNormSq at hq_ns; linarith, Or.inl him_lt⟩
  have hle' := hlpf'.2.2 (gaussNormConj q) (gaussNormConj_prime hq_pr) (by simpa using (hsup q 1 hq_pr).mp (by simpa using hq_dvd))
  intro heq; rw [heq] at hle'; exact gaussLexLT_irrefl _ (hle'.elim (fun h => gaussLexLT_trans h hlt_nc) (fun h => h ▸ hlt_nc))

theorem pven_guard_conj_tie_witnesses :
    (gaussNormConj ⟨5, 0⟩ = ⟨5, 0⟩ ∧ gaussNormConj ⟨1, 2⟩ = ⟨2, 1⟩ ∧ IsGaussLPF ⟨1, 2⟩ ⟨5, 0⟩ ∧ IsGaussLPF ⟨1, 2⟩ (gaussNormConj ⟨5, 0⟩) ∧ (⟨1, 2⟩ : GaussInt) ≠ gaussNormConj ⟨1, 2⟩) ∧
    (eisenNormConj ⟨7, 0⟩ = ⟨7, 0⟩ ∧ eisenNormConj ⟨3, 1⟩ = ⟨3, 2⟩ ∧ (⟨7, 0⟩ : EisenInt) = ⟨0, -1⟩ * (⟨3, 1⟩ * ⟨3, 2⟩) ∧ IsEisenLPF ⟨3, 1⟩ ⟨7, 0⟩ ∧ IsEisenGPF ⟨3, 2⟩ ⟨7, 0⟩) := by
  have hg := ig_lpf_guard1_norm5_conjugate_tie_breaking
  have hp31 : isEisenPrimaryPrime ⟨3, 1⟩ := eisenPrime_of_normSq_prime ⟨by norm_num, by norm_num⟩ (p := 7) (by norm_num) (by norm_num [eisenNormSq])
  have hp32 : isEisenPrimaryPrime ⟨3, 2⟩ := eisenPrime_of_normSq_prime ⟨by norm_num, by norm_num⟩ (p := 7) (by norm_num) (by norm_num [eisenNormSq])
  have he_fac : (⟨7, 0⟩ : EisenInt) = ⟨0, -1⟩ * (⟨3, 1⟩ * ⟨3, 2⟩) := by ext <;> norm_num
  have hlt31 : eisenLexLT ⟨3, 1⟩ ⟨3, 2⟩ := Or.inr ⟨by norm_num [eisenNormSq], Or.inr ⟨rfl, by norm_num⟩⟩
  have h7dvd : ∀ q : EisenInt, q ∣ ⟨7, 0⟩ → q ∣ ⟨3, 1⟩ * ⟨3, 2⟩ := fun q ⟨k, hk⟩ => ⟨⟨1, 1⟩ * k, by
    calc (⟨3, 1⟩ * ⟨3, 2⟩ : EisenInt) = ⟨1, 1⟩ * ⟨7, 0⟩ := by ext <;> norm_num
      _ = ⟨1, 1⟩ * (q * k) := by rw [hk]
      _ = q * (⟨1, 1⟩ * k) := by ring⟩
  have hnc12 : gaussNormConj ⟨1, 2⟩ = ⟨2, 1⟩ := by
    unfold gaussNormConj gaussPrimaryPart gaussPrimaryUnit gaussConj
    rw [ite_eq_right (fun h => by norm_num at h), ite_eq_right (fun h => by norm_num at h), ite_eq_right (fun h => by norm_num at h)]
    ext <;> simp [gaussI]
  exact ⟨⟨rfl, rfl, hg.2.2.2.2.2.2.2.2.1, hg.2.2.2.2.2.2.2.2.1, by rw [hnc12]; intro h; have := congrArg GaussInt.re h; norm_num at this⟩, ⟨rfl, rfl, he_fac,
    ⟨hp31, ⟨⟨0, -1⟩ * ⟨3, 2⟩, by rw [he_fac]; ring⟩, fun q hq hq7 => (isEisenPrimaryPrime_dvd_mul hq (h7dvd q hq7)).elim (fun h => by rw [hp31.2.2 q hq.1 hq.2.1 h]; exact Or.inr rfl) (fun h => by rw [hp32.2.2 q hq.1 hq.2.1 h]; exact Or.inl hlt31)⟩,
    ⟨hp32, ⟨⟨0, -1⟩ * ⟨3, 1⟩, by rw [he_fac]; ring⟩, fun q hq hq7 => (isEisenPrimaryPrime_dvd_mul hq (h7dvd q hq7)).elim (fun h => by rw [hp31.2.2 q hq.1 hq.2.1 h]; exact Or.inl hlt31) (fun h => by rw [hp32.2.2 q hq.1 hq.2.1 h]; exact Or.inr rfl)⟩⟩⟩

-- SECTION 4: PVEN-LABELED TIMING BURAU GAP POLYNOMIAL (`#055` 1D & 2D `FPSK` ROW)
noncomputable def oddPvenLabeledGapPolynomial (lo hi : ℕ) : MvPolynomial (Option ℕ) ℕ :=
  markedInteriorGapPolynomial (oddPrimeIndices lo hi) (fun n => (physicalGapLabelOf n).lpf) 1 2
noncomputable def rowCompositeRunPolynomial (G : Finset ℕ) : Polynomial ℚ :=
  ∑ ij ∈ directedGapPairs G G, (Polynomial.X : Polynomial ℚ) ^ ((Finset.Ioo ij.1 ij.2).card)
noncomputable def pvenToRunLengthHom {Species : Type*} : MvPolynomial (Option Species) ℕ →+* Polynomial ℚ :=
  MvPolynomial.eval₂Hom (Nat.castRingHom (Polynomial ℚ)) fun o => match o with | none => 1 | some _ => Polynomial.X

theorem pvenToRunLengthHom_markedInteriorGapPolynomial {Species : Type*} [DecidableEq Species] (G : Finset ℕ) (label : ℕ → Species) (base step : ℕ) :
    pvenToRunLengthHom (markedInteriorGapPolynomial G label base step) = rowCompositeRunPolynomial G := by
  let g : Option Species → Polynomial ℚ := fun o => match o with | none => 1 | some _ => Polynomial.X
  unfold pvenToRunLengthHom markedInteriorGapPolynomial rowCompositeRunPolynomial; rw [map_sum]; refine Finset.sum_congr rfl fun ij _ => ?_
  change MvPolynomial.eval₂ (Nat.castRingHom (Polynomial ℚ)) g (MvPolynomial.monomial (interiorGapDegrees label base step ij.1 ij.2) 1) = _
  have hsg : ∀ o : Option Species, ∀ n : ℕ, (Finsupp.single o n).prod (fun x k => g x ^ k) = g o ^ n := fun o n => Finsupp.prod_single_index (pow_zero (g o))
  rw [MvPolynomial.eval₂_monomial, map_one, one_mul, interiorGapDegrees,
    Finsupp.prod_add_index (fun _ _ => pow_zero _) (fun _ _ _ _ => pow_add _ _ _),
    hsg none, show g none ^ (step * (ij.2 - ij.1)) = 1 by simp [g], one_mul]
  induction (Finset.Ioo ij.1 ij.2) using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finsupp.prod_add_index (fun _ _ => pow_zero _) (fun _ _ _ _ => pow_add _ _ _),
      hsg (some (label (base + step * a))), ih, Finset.card_insert_of_notMem ha]; simp [g, pow_succ']
theorem pvenToRunLengthHom_oddPvenLabeledGapPolynomial (lo hi : ℕ) : pvenToRunLengthHom (oddPvenLabeledGapPolynomial lo hi) = oddCompositeRunPolynomial lo hi :=
  pvenToRunLengthHom_markedInteriorGapPolynomial _ _ 1 2
private lemma not_prime_of_mul {a b n : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (hab : a * b = n) : ¬ Nat.Prime n := fun hp => by
  rcases hp.eq_one_or_self_of_dvd a ⟨b, hab.symm⟩ with h1 | h1 <;> nlinarith
private lemma lpf_eq_of_minFac {n p : ℕ} (hn2 : 2 ≤ n) (hp : Nat.Prime p) (hdvd : p ∣ n) (hsmall : ∀ d : ℕ, 2 ≤ d → d < p → ¬ (d ∣ n)) : (physicalGapLabelOf n).lpf = p := by
  have hmf := Nat.minFac_prime (by linarith : n ≠ 1); change unitYV4 n = p; rw [(c03_unitYV4_eq_minFac_and_unitZV4_eq_div hn2).1]
  exact le_antisymm (Nat.minFac_le_of_dvd hp.two_le hdvd) (by by_contra hlt; exact hsmall n.minFac hmf.two_le (lt_of_not_ge hlt) (Nat.minFac_dvd n))
private lemma not_dvd_of_mod {d n : ℕ} (h : n % d ≠ 0) : ¬ (d ∣ n) := fun hd => h (Nat.mod_eq_zero_of_dvd hd)
private lemma pair_directedGapPairs {a b : ℕ} (hab : a < b) : directedGapPairs {a, b} {a, b} = {(a, b)} := by
  ext ⟨i, j⟩; simp only [directedGapPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  refine ⟨fun ⟨⟨hi, hj⟩, hlt, _⟩ => ?_, fun ⟨rfl, rfl⟩ => ⟨⟨Or.inl rfl, Or.inr rfl⟩, hab, Finset.disjoint_left.mpr fun x hx hxG => by
    simp only [Finset.mem_Ioo, Finset.mem_insert, Finset.mem_singleton] at hx hxG; rcases hxG with rfl | rfl <;> linarith⟩⟩
  rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
  · exact absurd hlt (lt_irrefl _)
  · exact ⟨rfl, rfl⟩
  · exfalso; linarith
  · exact absurd hlt (lt_irrefl _)
private lemma finset_Ioo_len6 (a : ℕ) : Finset.Ioo a (a + 7) = {a + 1, a + 2, a + 3, a + 4, a + 5, a + 6} := by
  ext k; simp only [Finset.mem_Ioo, Finset.mem_insert, Finset.mem_singleton]
  refine ⟨fun ⟨hlo, hhi⟩ => ?_, fun h => by rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> constructor <;> linarith⟩
  have hk : k = (a + 1) + (k - (a + 1)) := (Nat.add_sub_of_le hlo).symm
  match hd : k - (a + 1) with | 0 => left; linarith | 1 => right; left; linarith | 2 => right; right; left; linarith | 3 => right; right; right; left; linarith | 4 => right; right; right; right; left; linarith | 5 => right; right; right; right; right; linarith | _ + 6 => exfalso; linarith
theorem oddPvenLabeledGapPolynomial_113_127_witness :
    let deg := interiorGapDegrees (fun n => (physicalGapLabelOf n).lpf) 1 2 56 63
    oddPrimeIndices 56 63 = {56, 63} ∧ directedGapPairs (oddPrimeIndices 56 63) (oddPrimeIndices 56 63) = {(56, 63)} ∧
    oddPvenLabeledGapPolynomial 56 63 = MvPolynomial.monomial deg 1 ∧
    deg none = 14 ∧ deg (some 3) = 2 ∧ deg (some 5) = 2 ∧ deg (some 7) = 1 ∧ deg (some 11) = 1 ∧
    pvenToRunLengthHom (oddPvenLabeledGapPolynomial 56 63) = (Polynomial.X : Polynomial ℚ) ^ 6 := by
  have h115 : (physicalGapLabelOf 115).lpf = 5 := lpf_eq_of_minFac (by norm_num) (by norm_num) ⟨23, by norm_num⟩ fun d _ _ => by match d with | 0 | 1 => linarith | 2 | 3 | 4 => exact not_dvd_of_mod (by norm_num) | _ + 5 => linarith
  have h117 : (physicalGapLabelOf 117).lpf = 3 := lpf_eq_of_minFac (by norm_num) (by norm_num) ⟨39, by norm_num⟩ fun d _ _ => by match d with | 0 | 1 => linarith | 2 => exact not_dvd_of_mod (by norm_num) | _ + 3 => linarith
  have h119 : (physicalGapLabelOf 119).lpf = 7 := lpf_eq_of_minFac (by norm_num) (by norm_num) ⟨17, by norm_num⟩ fun d _ _ => by match d with | 0 | 1 => linarith | 2 | 3 | 4 | 5 | 6 => exact not_dvd_of_mod (by norm_num) | _ + 7 => linarith
  have h121 : (physicalGapLabelOf 121).lpf = 11 := lpf_eq_of_minFac (by norm_num) (by norm_num) ⟨11, by norm_num⟩ fun d _ _ => by match d with | 0 | 1 => linarith | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 => exact not_dvd_of_mod (by norm_num) | _ + 11 => linarith
  have h123 : (physicalGapLabelOf 123).lpf = 3 := lpf_eq_of_minFac (by norm_num) (by norm_num) ⟨41, by norm_num⟩ fun d _ _ => by match d with | 0 | 1 => linarith | 2 => exact not_dvd_of_mod (by norm_num) | _ + 3 => linarith
  have h125 : (physicalGapLabelOf 125).lpf = 5 := lpf_eq_of_minFac (by norm_num) (by norm_num) ⟨25, by norm_num⟩ fun d _ _ => by match d with | 0 | 1 => linarith | 2 | 3 | 4 => exact not_dvd_of_mod (by norm_num) | _ + 5 => linarith
  have hG : oddPrimeIndices 56 63 = {56, 63} := by
    ext k; unfold oddPrimeIndices; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun ⟨⟨hlo, hhi⟩, hp⟩ => ?_, fun h => by rcases h with rfl | rfl <;> exact ⟨⟨by norm_num, by norm_num⟩, by norm_num⟩⟩
    have hk : k = 56 + (k - 56) := (Nat.add_sub_of_le hlo).symm
    match hd : k - 56 with | 0 => left; linarith | 7 => right; linarith | 1 => exfalso; rw [hk, hd] at hp; exact not_prime_of_mul (by norm_num) (by norm_num) (rfl : 5 * 23 = 1 + 2 * (56 + 1)) hp | 2 => exfalso; rw [hk, hd] at hp; exact not_prime_of_mul (by norm_num) (by norm_num) (rfl : 3 * 39 = 1 + 2 * (56 + 2)) hp | 3 => exfalso; rw [hk, hd] at hp; exact not_prime_of_mul (by norm_num) (by norm_num) (rfl : 7 * 17 = 1 + 2 * (56 + 3)) hp | 4 => exfalso; rw [hk, hd] at hp; exact not_prime_of_mul (by norm_num) (by norm_num) (rfl : 11 * 11 = 1 + 2 * (56 + 4)) hp | 5 => exfalso; rw [hk, hd] at hp; exact not_prime_of_mul (by norm_num) (by norm_num) (rfl : 3 * 41 = 1 + 2 * (56 + 5)) hp | 6 => exfalso; rw [hk, hd] at hp; exact not_prime_of_mul (by norm_num) (by norm_num) (rfl : 5 * 25 = 1 + 2 * (56 + 6)) hp | _ + 8 => exfalso; linarith
  have hP : directedGapPairs (oddPrimeIndices 56 63) (oddPrimeIndices 56 63) = {(56, 63)} := hG ▸ pair_directedGapPairs (by norm_num)
  have hcnt : ∀ s : ℕ, interiorGapDegrees (fun n => (physicalGapLabelOf n).lpf) 1 2 56 63 (some s) = (if 5 = s then 1 else 0) + ((if 3 = s then 1 else 0) + ((if 7 = s then 1 else 0) + ((if 11 = s then 1 else 0) + ((if 3 = s then 1 else 0) + (if 5 = s then 1 else 0))))) := fun s => by
    rw [interiorGapDegrees_speciesCount, finset_Ioo_len6 56, Finset.card_filter]; repeat rw [Finset.sum_insert (by simp)]
    rw [Finset.sum_singleton, show 1 + 2 * 57 = 115 by norm_num, h115, show 1 + 2 * 58 = 117 by norm_num, h117, show 1 + 2 * 59 = 119 by norm_num, h119, show 1 + 2 * 60 = 121 by norm_num, h121, show 1 + 2 * 61 = 123 by norm_num, h123, show 1 + 2 * 62 = 125 by norm_num, h125]
  have hnone : interiorGapDegrees (fun n => (physicalGapLabelOf n).lpf) 1 2 56 63 none = 14 := by simp only [interiorGapDegrees, Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply, Finset.sum_apply']; simp
  refine ⟨hG, hP, by unfold oddPvenLabeledGapPolynomial markedInteriorGapPolynomial; rw [hP, Finset.sum_singleton], hnone, by rw [hcnt 3]; norm_num, by rw [hcnt 5]; norm_num, by rw [hcnt 7]; norm_num, by rw [hcnt 11]; norm_num, ?_⟩
  rw [pvenToRunLengthHom_oddPvenLabeledGapPolynomial]; unfold oddCompositeRunPolynomial; rw [hP, Finset.sum_singleton, Nat.card_Ioo]; norm_num

def gaussLPFOf (α : GaussInt) : GaussInt :=
  if 2 ≤ gaussNormSq α then
    let N := (gaussNormSq α).toNat
    let ds := ((List.range N).flatMap fun (i : ℕ) =>
      (List.range (N + 1)).map fun (j : ℕ) => (⟨(i : ℤ) + 1, (j : ℤ)⟩ : GaussInt)).filter
        (fun q => if isGaussPrimaryPrime q ∧ q ∣ α then true else false)
    match ds with
    | [] => 0
    | d :: rest => gaussMinLexList d rest
  else 0

private lemma mem_gaussBoxDiv_iff {α q : GaussInt} (hα : α ≠ 0) :
    q ∈ (((List.range (gaussNormSq α).toNat).flatMap fun (i : ℕ) =>
      (List.range ((gaussNormSq α).toNat + 1)).map fun (j : ℕ) => (⟨(i : ℤ) + 1, (j : ℤ)⟩ : GaussInt)).filter
        (fun q => if isGaussPrimaryPrime q ∧ q ∣ α then true else false)) ↔ isGaussPrimaryPrime q ∧ q ∣ α := by
  rw [List.mem_filter]; constructor
  · rintro ⟨_, h⟩; exact (iteBool_eq_true_pven _).mp h
  · rintro ⟨hq, hqd⟩
    have hle : q.re * q.re + q.im * q.im ≤ gaussNormSq α := by
      rcases hqd with ⟨k, hk⟩; have hk_ne : k ≠ 0 := fun h0 => hα (by rw [hk, h0, mul_zero])
      have hk1 : 1 ≤ gaussNormSq k := (gaussNormSq_pos_iff k).mpr hk_ne
      have hmul := congrArg gaussNormSq hk; rw [gaussNormSq_mul] at hmul; unfold gaussNormSq at hmul hk1 ⊢; nlinarith [hq.2.1]
    refine ⟨?_, (iteBool_eq_true_pven _).mpr ⟨hq, hqd⟩⟩
    rw [List.mem_flatMap]; refine ⟨(q.re - 1).toNat, List.mem_range.mpr ?_, ?_⟩
    · have hr1 : 1 ≤ q.re := Int.add_one_le_of_lt hq.1.1; have hsq : q.re ≤ q.re * q.re := by nlinarith
      rw [← Int.ofNat_lt, Int.toNat_of_nonneg (by linarith), Int.toNat_of_nonneg (gaussNormSq_nonneg α)]; linarith [mul_self_nonneg q.im]
    · rw [List.mem_map]; refine ⟨q.im.toNat, List.mem_range.mpr ?_, ?_⟩
      · have him_nn : 0 ≤ q.im := hq.1.2
        have hsq : q.im ≤ q.im * q.im := (eq_or_lt_of_le him_nn).elim (fun h0 => by rw [← h0]; norm_num) (fun hp => by have := Int.add_one_le_of_lt hp; nlinarith)
        rw [← Int.ofNat_lt, Int.toNat_of_nonneg him_nn, Nat.cast_add, Nat.cast_one, Int.toNat_of_nonneg (gaussNormSq_nonneg α)]; linarith [mul_self_nonneg q.re]
      · ext <;> [ (dsimp only; rw [Int.toNat_of_nonneg (by linarith [hq.1.1] : 0 ≤ q.re - 1)]; ring); exact Int.toNat_of_nonneg hq.1.2 ]

private lemma gaussMinLexList_spec_pven : ∀ (xs : List GaussInt) (m : GaussInt),
    gaussMinLexList m xs ∈ m :: xs ∧ ∀ q ∈ m :: xs, gaussLexLE (gaussMinLexList m xs) q
  | [], m => ⟨List.mem_cons_self, fun q hq => (List.mem_singleton.mp hq) ▸ Or.inr rfl⟩
  | x :: rest, m => by
    simp only [gaussMinLexList]
    by_cases hxm : gaussLexLT x m
    · rw [ite_eq_left hxm]; obtain ⟨hm, hall⟩ := gaussMinLexList_spec_pven rest x
      refine ⟨(List.mem_cons.mp hm).elim (fun heq => by rw [heq]; exact List.mem_cons_of_mem m List.mem_cons_self) (fun hr => List.mem_cons_of_mem m (List.mem_cons_of_mem x hr)), fun q hq => ?_⟩
      rcases List.mem_cons.mp hq with rfl | hq'
      · exact (hall x List.mem_cons_self).elim (fun h => Or.inl (gaussLexLT_trans h hxm)) (fun h => by rw [h]; exact Or.inl hxm)
      · exact hall q hq'
    · rw [ite_eq_right hxm]; obtain ⟨hm, hall⟩ := gaussMinLexList_spec_pven rest m
      refine ⟨(List.mem_cons.mp hm).elim (fun heq => by rw [heq]; exact List.mem_cons_self) (fun hr => List.mem_cons_of_mem m (List.mem_cons_of_mem x hr)), fun q hq => ?_⟩
      rcases List.mem_cons.mp hq with rfl | hq'; exact hall q List.mem_cons_self
      rcases List.mem_cons.mp hq' with rfl | hq''
      · exact (gaussLexLT_trichotomy q m).elim (fun h => absurd h hxm) (fun h => h.elim (fun heq => heq ▸ hall m List.mem_cons_self) (fun hgt => (hall m List.mem_cons_self).elim (fun h => Or.inl (gaussLexLT_trans h hgt)) (fun h => by rw [h]; exact Or.inl hgt)))
      · exact hall q (List.mem_cons_of_mem m hq'')

theorem isGaussLPF_gaussLPFOf {α : GaussInt} (h2 : 2 ≤ gaussNormSq α) : IsGaussLPF (gaussLPFOf α) α := by
  have hα_ne : α ≠ 0 := (gaussNormSq_pos_iff α).mp (by linarith)
  obtain ⟨π₀, hπ₀⟩ := exists_isGaussLPF h2
  let ds := ((List.range (gaussNormSq α).toNat).flatMap fun (i : ℕ) =>
    (List.range ((gaussNormSq α).toNat + 1)).map fun (j : ℕ) => (⟨(i : ℤ) + 1, (j : ℤ)⟩ : GaussInt)).filter
      (fun q => if isGaussPrimaryPrime q ∧ q ∣ α then true else false)
  have hne : ds ≠ [] := fun hemp => by
    have hm := (mem_gaussBoxDiv_iff hα_ne).mpr ⟨hπ₀.1, hπ₀.2.1⟩; change π₀ ∈ ds at hm; rw [hemp] at hm; simp at hm
  unfold gaussLPFOf; rw [ite_eq_left h2]; dsimp only
  cases hlst : ((List.range (gaussNormSq α).toNat).flatMap fun (i : ℕ) =>
    (List.range ((gaussNormSq α).toNat + 1)).map fun (j : ℕ) => (⟨(i : ℤ) + 1, (j : ℤ)⟩ : GaussInt)).filter
      (fun q => if isGaussPrimaryPrime q ∧ q ∣ α then true else false) with
  | nil => exact absurd hlst hne
  | cons d rest =>
    obtain ⟨hm, hall⟩ := gaussMinLexList_spec_pven rest d
    obtain ⟨hpr, hdvd⟩ := (mem_gaussBoxDiv_iff hα_ne).mp (hlst ▸ hm)
    exact ⟨hpr, hdvd, fun q hq hqd => hall q (hlst ▸ (mem_gaussBoxDiv_iff hα_ne).mpr ⟨hq, hqd⟩)⟩
theorem gaussLPFOf_eq_of_isGaussLPF {α π : GaussInt} (h2 : 2 ≤ gaussNormSq α) (hlpf : IsGaussLPF π α) : gaussLPFOf α = π :=
  isGaussLPF_unique (isGaussLPF_gaussLPFOf h2) hlpf

def rowBaseX (y : ℤ) : ℕ := if y % 2 = 0 then 1 else 0
def gaussRowPrimeIndices (y : ℤ) (lo hi : ℕ) : Finset ℕ :=
  (Finset.Icc lo hi).filter (fun k => isGaussPrimaryPrime ⟨((rowBaseX y + 2 * k : ℕ) : ℤ), y⟩)
noncomputable def gaussRowPvenGapPoly (y : ℤ) (lo hi : ℕ) : MvPolynomial (Option GaussInt) ℕ :=
  markedInteriorGapPolynomial (gaussRowPrimeIndices y lo hi) (fun x => gaussLPFOf ⟨(x : ℤ), y⟩) (rowBaseX y) 2
theorem gaussRowPvenGapPoly_scalar_collapse (y : ℤ) (lo hi : ℕ) :
    pvenToRunLengthHom (gaussRowPvenGapPoly y lo hi) = rowCompositeRunPolynomial (gaussRowPrimeIndices y lo hi) :=
  pvenToRunLengthHom_markedInteriorGapPolynomial _ _ _ _

private lemma gaussPrime_of_normSq_prime_local {π : GaussInt} (hQ : gaussInPrimaryQ1 π) {p : ℕ} (hp : Nat.Prime p) (hns : gaussNormSq π = (p : ℤ)) : isGaussPrimaryPrime π := by
  rw [gaussPrime_iff_squareCutoff hQ (by rw [hns]; exact_mod_cast hp.two_le)]; intro δ _ hδ2 hsq ⟨γ, hγ⟩
  have hmul : (p : ℤ) = gaussNormSq δ * gaussNormSq γ := by rw [← hns, hγ, gaussNormSq_mul]
  rcases hp.eq_one_or_self_of_dvd _ ⟨(gaussNormSq γ).toNat, by rw [← Int.ofNat_inj, Nat.cast_mul, Int.toNat_of_nonneg (gaussNormSq_nonneg δ), Int.toNat_of_nonneg (gaussNormSq_nonneg γ), ← hmul]⟩ with h1 | hp_eq
  · linarith [show gaussNormSq δ = 1 by rw [← Int.toNat_of_nonneg (gaussNormSq_nonneg δ), h1]; rfl]
  · have hδ_eq : gaussNormSq δ = (p : ℤ) := by rw [← Int.toNat_of_nonneg (gaussNormSq_nonneg δ), hp_eq]
    have hp2 : (2 : ℤ) ≤ (p : ℤ) := (by exact_mod_cast hp.two_le); rw [hns, hδ_eq] at hsq; nlinarith

theorem gaussRowPvenGapPoly_y1_40_to_54_witness :
    let deg := interiorGapDegrees (fun x => gaussLPFOf ⟨(x : ℤ), 1⟩) (rowBaseX 1) 2 20 27
    gaussRowPrimeIndices 1 20 27 = {20, 27} ∧ gaussRowPvenGapPoly 1 20 27 = MvPolynomial.monomial deg 1 ∧
    deg (some ⟨1, 2⟩) = 1 ∧ deg (some ⟨2, 1⟩) = 2 ∧ pvenToRunLengthHom (gaussRowPvenGapPoly 1 20 27) = (Polynomial.X : Polynomial ℚ) ^ 6 := by
  have hb0 : rowBaseX 1 = 0 := by unfold rowBaseX; exact ite_eq_right (by norm_num)
  have hnotp : ∀ {x : ℤ} (δ γ : GaussInt), gaussInPrimaryQ1 δ → 2 ≤ gaussNormSq δ → δ ≠ ⟨x, 1⟩ → δ * γ = ⟨x, 1⟩ → ¬ isGaussPrimaryPrime ⟨x, 1⟩ :=
    fun δ γ hδQ hδ2 hne hmul hpr => hne (hpr.2.2 δ hδQ hδ2 ⟨γ, hmul.symm⟩)
  have hG : gaussRowPrimeIndices 1 20 27 = {20, 27} := by
    ext k; unfold gaussRowPrimeIndices; rw [hb0]; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton, zero_add]
    refine ⟨fun ⟨⟨hlo, hhi⟩, hp⟩ => ?_, fun h => by
      rcases h with rfl | rfl
      · exact ⟨⟨by norm_num, by norm_num⟩, gaussPrime_of_normSq_prime_local ⟨by norm_num, by norm_num⟩ (p := 1601) (by norm_num) (by norm_num [gaussNormSq])⟩
      · exact ⟨⟨by norm_num, by norm_num⟩, gaussPrime_of_normSq_prime_local ⟨by norm_num, by norm_num⟩ (p := 2917) (by norm_num) (by norm_num [gaussNormSq])⟩⟩
    have hk : k = 20 + (k - 20) := (Nat.add_sub_of_le hlo).symm
    match hd : k - 20 with | 0 => left; linarith | 7 => right; linarith | 1 => exfalso; rw [hk, hd] at hp; norm_num at hp; exact hnotp ⟨2, 1⟩ ⟨17, -8⟩ ⟨by norm_num, by norm_num⟩ (by norm_num [gaussNormSq]) (by intro h; have := congrArg GaussInt.re h; norm_num at this) (by ext <;> norm_num) hp | 2 => exfalso; rw [hk, hd] at hp; norm_num at hp; exact hnotp ⟨2, 3⟩ ⟨7, -10⟩ ⟨by norm_num, by norm_num⟩ (by norm_num [gaussNormSq]) (by intro h; have := congrArg GaussInt.re h; norm_num at this) (by ext <;> norm_num) hp | 3 => exfalso; rw [hk, hd] at hp; norm_num at hp; exact hnotp ⟨5, 2⟩ ⟨8, -3⟩ ⟨by norm_num, by norm_num⟩ (by norm_num [gaussNormSq]) (by intro h; have := congrArg GaussInt.re h; norm_num at this) (by ext <;> norm_num) hp | 4 => exfalso; rw [hk, hd] at hp; norm_num at hp; exact hnotp ⟨1, 2⟩ ⟨10, -19⟩ ⟨by norm_num, by norm_num⟩ (by norm_num [gaussNormSq]) (by intro h; have := congrArg GaussInt.re h; norm_num at this) (by ext <;> norm_num) hp | 5 => exfalso; rw [hk, hd] at hp; norm_num at hp; exact hnotp ⟨4, 5⟩ ⟨5, -6⟩ ⟨by norm_num, by norm_num⟩ (by norm_num [gaussNormSq]) (by intro h; have := congrArg GaussInt.re h; norm_num at this) (by ext <;> norm_num) hp | 6 => exfalso; rw [hk, hd] at hp; norm_num at hp; exact hnotp ⟨2, 1⟩ ⟨21, -10⟩ ⟨by norm_num, by norm_num⟩ (by norm_num [gaussNormSq]) (by intro h; have := congrArg GaussInt.re h; norm_num at this) (by ext <;> norm_num) hp | _ + 8 => exfalso; linarith
  have hP : directedGapPairs (gaussRowPrimeIndices 1 20 27) (gaussRowPrimeIndices 1 20 27) = {(20, 27)} := hG ▸ pair_directedGapPairs (by norm_num)
  have hle5 : ∀ π : GaussInt, isGaussPrimaryPrime π → gaussNormSq π ≤ 5 → π = ⟨1, 1⟩ ∨ π = ⟨1, 2⟩ ∨ π = ⟨2, 1⟩ := fun π hπ h5 => by
    rcases gaussPrimaryPrime_normSq_two_or_ge_five hπ with rfl | hge5; · exact Or.inl rfl
    · right; have h5eq : π.re * π.re + π.im * π.im = 5 := by unfold gaussNormSq at h5 hge5; linarith
      have hr1 : 1 ≤ π.re := Int.add_one_le_of_lt hπ.1.1; have hre2 : π.re ≤ 2 := by nlinarith [mul_self_nonneg π.im]
      rcases eq_or_lt_of_le hr1 with hr_1 | hr_gt1
      · left; rw [← hr_1] at h5eq; ext <;> [exact hr_1.symm; exact (by nlinarith [hπ.1.2] : π.im = 2)]
      · right; have hr_2 : π.re = 2 := le_antisymm hre2 (Int.add_one_le_of_lt hr_gt1); rw [hr_2] at h5eq; ext <;> [exact hr_2; exact (by nlinarith [hπ.1.2] : π.im = 1)]
  have hp12 := ig_lpf_guard1_norm5_conjugate_tie_breaking.2.2.1; have hp21 := ig_lpf_guard1_norm5_conjugate_tie_breaking.2.2.2.1
  have hnd11 : ∀ x : ℤ, x % 2 = 0 → ¬ ((⟨1, 1⟩ : GaussInt) ∣ ⟨x, 1⟩) := fun x hx => (gauss_oddNorm_preFilter_classes_and_mod4 ⟨x, 1⟩).2.1.mpr (Or.inr ⟨hx, by norm_num⟩)
  have hnd12 : ∀ x : ℤ, (1 - 2 * x) % 5 ≠ 0 → ¬ ((⟨1, 2⟩ : GaussInt) ∣ ⟨x, 1⟩) := fun x hx ⟨q, hq⟩ => by
    have hr := congrArg GaussInt.re hq; have hi := congrArg GaussInt.im hq; simp at hr hi; exact hx (Int.emod_eq_zero_of_dvd ⟨q.im, by linarith⟩)
  have hlpf21 : ∀ x : ℤ, x % 2 = 0 → (⟨2, 1⟩ : GaussInt) ∣ ⟨x, 1⟩ → (1 - 2 * x) % 5 ≠ 0 → gaussLPFOf ⟨x, 1⟩ = ⟨2, 1⟩ := fun x hx hd hx5 =>
    gaussLPFOf_eq_of_isGaussLPF (by rcases hd with ⟨k, hk⟩; have hk0 : k ≠ 0 := fun h0 => (by rw [h0, mul_zero] at hk; have := congrArg GaussInt.im hk; norm_num at this); have h1 : 1 ≤ gaussNormSq k := (gaussNormSq_pos_iff k).mpr hk0; have hm := congrArg gaussNormSq hk; rw [gaussNormSq_mul] at hm; unfold gaussNormSq at hm h1 ⊢; dsimp only at hm h1 ⊢; nlinarith) ⟨hp21, hd, fun q hq hqd =>
      (lt_or_ge 5 (gaussNormSq q)).elim (fun hgt => Or.inl (Or.inl (by norm_num [gaussNormSq]; exact hgt))) fun hle =>
        (hle5 q hq hle).elim (fun h => absurd (h ▸ hqd) (hnd11 x hx)) fun h2 =>
          h2.elim (fun h => absurd (h ▸ hqd) (hnd12 x hx5)) fun h => Or.inr h.symm⟩
  have h42_own := hlpf21 42 (by norm_num) ⟨⟨17, -8⟩, by ext <;> norm_num⟩ (by norm_num); have h52_own := hlpf21 52 (by norm_num) ⟨⟨21, -10⟩, by ext <;> norm_num⟩ (by norm_num)
  have h48_own : gaussLPFOf ⟨48, 1⟩ = ⟨1, 2⟩ := gaussLPFOf_eq_of_isGaussLPF (by norm_num [gaussNormSq]) ⟨hp12, ⟨⟨10, -19⟩, by ext <;> norm_num⟩, fun q hq hqd => by
    rcases lt_or_ge 5 (gaussNormSq q) with hgt | hle; · exact Or.inl (Or.inl (by norm_num [gaussNormSq]; exact hgt))
    · rcases hle5 q hq hle with rfl | rfl | rfl; · exact absurd hqd (hnd11 48 (by norm_num))
      · exact Or.inr rfl
      · exact Or.inl (Or.inr ⟨by norm_num [gaussNormSq], Or.inl (by norm_num)⟩)⟩
  have h_ne5 : ∀ x : ℤ, 2 ≤ gaussNormSq ⟨x, 1⟩ → (x * x + 1) % 5 ≠ 0 → gaussLPFOf ⟨x, 1⟩ ≠ ⟨1, 2⟩ ∧ gaussLPFOf ⟨x, 1⟩ ≠ ⟨2, 1⟩ := fun x hx2 hx5 =>
    let hn := fun π (h5 : gaussNormSq π = 5) (h : gaussLPFOf ⟨x, 1⟩ = π) => by
      rcases h ▸ (isGaussLPF_gaussLPFOf hx2).2.1 with ⟨k, hk⟩; have hm := congrArg gaussNormSq hk; rw [gaussNormSq_mul, h5] at hm; exact hx5 (Int.emod_eq_zero_of_dvd ⟨gaussNormSq k, by unfold gaussNormSq at hm ⊢; linarith⟩)
    ⟨hn ⟨1, 2⟩ (by norm_num [gaussNormSq]), hn ⟨2, 1⟩ (by norm_num [gaussNormSq])⟩
  have h44_ne := h_ne5 44 (by norm_num [gaussNormSq]) (by norm_num); have h46_ne := h_ne5 46 (by norm_num [gaussNormSq]) (by norm_num); have h50_ne := h_ne5 50 (by norm_num [gaussNormSq]) (by norm_num)
  have hcnt : ∀ π : GaussInt, interiorGapDegrees (fun x => gaussLPFOf ⟨(x : ℤ), 1⟩) (rowBaseX 1) 2 20 27 (some π) =
      (if (⟨2, 1⟩ : GaussInt) = π then 1 else 0) + ((if gaussLPFOf ⟨44, 1⟩ = π then 1 else 0) + ((if gaussLPFOf ⟨46, 1⟩ = π then 1 else 0) +
        ((if (⟨1, 2⟩ : GaussInt) = π then 1 else 0) + ((if gaussLPFOf ⟨50, 1⟩ = π then 1 else 0) + (if (⟨2, 1⟩ : GaussInt) = π then 1 else 0))))) := fun π => by
    rw [interiorGapDegrees_speciesCount, hb0, finset_Ioo_len6 20, Finset.card_filter]; repeat rw [Finset.sum_insert (by simp)]
    rw [Finset.sum_singleton, show ((0 + 2 * 21 : ℕ) : ℤ) = 42 by norm_num, h42_own, show ((0 + 2 * 22 : ℕ) : ℤ) = 44 by norm_num,
      show ((0 + 2 * 23 : ℕ) : ℤ) = 46 by norm_num, show ((0 + 2 * 24 : ℕ) : ℤ) = 48 by norm_num, h48_own,
      show ((0 + 2 * 25 : ℕ) : ℤ) = 50 by norm_num, show ((0 + 2 * 26 : ℕ) : ℤ) = 52 by norm_num, h52_own]
  have h12ne21 : (⟨2, 1⟩ : GaussInt) ≠ ⟨1, 2⟩ := fun h => by have := congrArg GaussInt.re h; norm_num at this
  refine ⟨hG, by unfold gaussRowPvenGapPoly markedInteriorGapPolynomial; rw [hP, Finset.sum_singleton],
    by rw [hcnt]; simp only [ite_eq_right h12ne21, ite_eq_right h44_ne.1, ite_eq_right h46_ne.1, ite_eq_right h50_ne.1]; norm_num,
    by rw [hcnt]; simp only [ite_eq_right h44_ne.2, ite_eq_right h46_ne.2, ite_eq_right h12ne21.symm, ite_eq_right h50_ne.2]; norm_num,
    by rw [gaussRowPvenGapPoly_scalar_collapse]; unfold rowCompositeRunPolynomial; rw [hP, Finset.sum_singleton, Nat.card_Ioo]; norm_num⟩

-- SECTION 5: SUMMARY THEOREM FOR `Run4FPSKAndPvenClosureHub`
theorem imaginary_pven_well_order_and_burau_gap_summary :
    (∀ (α : EisenInt) (_h2 : 2 ≤ eisenNormSq α), ∃ π : EisenInt, IsEisenLPF π α ∧ IsEisenGPF (eisenGPFOf α) α) ∧
    ((⟨4, 2⟩ : EisenInt) = ⟨2, 0⟩ * ⟨2, 1⟩ ∧ IsEisenLPF ⟨2, 1⟩ ⟨4, 2⟩ ∧ ¬ IsEisenLPF ⟨2, 0⟩ ⟨4, 2⟩ ∧ bPulseEisen ⟨2, 0⟩ ⟨4, 2⟩ = 1) ∧
    (IsValidIdealHNF 23 ⟨2, 0, 1⟩ ∧ IsValidIdealHNF 23 ⟨2, 1, 1⟩ ∧ idealMul (⟨2, 0, 1⟩ : IdealHNF 23) ⟨2, 1, 1⟩ = ⟨2, 0, 2⟩) ∧
    (gaussNormConj ⟨1, 2⟩ = ⟨2, 1⟩ ∧ eisenNormConj ⟨3, 1⟩ = ⟨3, 2⟩) ∧
    (∀ lo hi : ℕ, pvenToRunLengthHom (oddPvenLabeledGapPolynomial lo hi) = oddCompositeRunPolynomial lo hi) ∧
    pvenToRunLengthHom (oddPvenLabeledGapPolynomial 56 63) = (Polynomial.X : Polynomial ℚ) ^ 6 ∧
    pvenToRunLengthHom (gaussRowPvenGapPoly 1 20 27) = (Polynomial.X : Polynomial ℚ) ^ 6 :=
  ⟨fun _ h2 => ⟨eisenLPFOf _, isEisenLPF_eisenLPFOf h2, isEisenGPF_eisenGPFOf h2⟩,
    ⟨pven_guard_e1_eisenstein_dyadic_priority.1, pven_guard_e1_eisenstein_dyadic_priority.2.2.2.2.2.2.2.1,
      pven_guard_e1_eisenstein_dyadic_priority.2.2.2.2.2.2.2.2.2.1, pven_guard_e1_eisenstein_dyadic_priority.2.2.2.2.2.2.2.2.2.2⟩,
    ⟨d23_dyadic_split_ideal_screen.1, d23_dyadic_split_ideal_screen.2.1, d23_dyadic_split_ideal_screen.2.2.2.2.1⟩,
    ⟨pven_guard_conj_tie_witnesses.1.2.1, pven_guard_conj_tie_witnesses.2.2.1⟩,
    pvenToRunLengthHom_oddPvenLabeledGapPolynomial,
    oddPvenLabeledGapPolynomial_113_127_witness.2.2.2.2.2.2.2.2,
    gaussRowPvenGapPoly_y1_40_to_54_witness.2.2.2.2⟩

end

end ExactFlickerTheorem.RiemannHypothesis.Research.ImaginaryPvenWellOrderAndBurauGapBridge
