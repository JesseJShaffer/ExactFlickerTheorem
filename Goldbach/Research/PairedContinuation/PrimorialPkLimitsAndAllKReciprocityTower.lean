import FlickerWaveform.EuclideanAnchorBridge
import ExactSpecies.PrimeEX.ExSquareExCubeAbsorbers
import ExactSpecies.RSC_canonicalDefinitions
import Goldbach.Research.PairedContinuation.AllKReciprocityNewtonSpeciesAndCollapsingOnset
import LegendreClosure.KRootReciprocalTower

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.PrimorialPkLimitsAndAllKReciprocityTower

open scoped BigOperators
open ExactFlickerTheorem.FlickerWaveform.EuclideanAnchorBridge
open ExactFlickerTheorem.ExactSpecies.PrimeEX.PrimeExDefinitions
open ExactFlickerTheorem.ExactSpecies.PrimeEX.DehydratingPrimeEx
open ExactFlickerTheorem.ExactSpecies.PrimeEX.ExSquareExCubeAbsorbers
open ExactFlickerTheorem.ExactSpecies.RSC_canonicalDefinitions
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.OverlapFrontiersAndForestCapsArchiveImport
  (isRough)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.AllKReciprocityNewtonSpeciesAndCollapsingOnset
  (all_k_reciprocity_multiplicity_and_depth_lt sqFreePart sqRootPart canonical_DT2_eq_and_squarefree)
open ExactFlickerTheorem.Topologies.Domains.ExactExponentDomains_PrimeEx
  (eDepthExec eDepthExec_spec mem_primeDivisorSupport_iff)

attribute [local instance 10] Classical.propDecidable

/-!
# `G2.49` — Primorial `P_k#` Contributor Limits, Rough `K`-orial Shifts & All-`k` `X^k` Zero-Slack Tower

Pure discrete `ℕ / ℤ / ℚ` (`LAW-4` & `LAW-5` clean: zero `ℝ`/`ℂ`/`Analysis` imports, zero prohibited
tactics or kernel limit overrides):

1. **Primorial `P_k#` Exact First-`P-k` & Contributor Bounds (`P_4# = 210` is the first `P-4`):**
   - `primorialProd k = ∏_{j < k} nativePrimeAt j` (bound directly to `#151` `primorialAnchor`).
   - Proves `Squarefree (primorialProd k)`, `(primorialProd k).primeFactors.card = k`, `IsPurePk k (primorialProd k)`,
     that every `n ≥ 1` with at least `k` distinct prime divisors satisfies `primorialProd k ≤ n`,
     and every `n < primorialProd (k + 1)` has strictly `≤ k` distinct prime contributors.
   - Certifies `primorialProd 4 = 210` (`P_4# = 210`).
2. **Rough `K`-orial Contributor Bounds (`korialPrimeProd m k = ∏_{j < k} nativePrimeAt (m + j)`):**
   - Shifts the Primorial contributor cap cleanly onto any `(nativePrimeAt m)`-rough carrier.
3. **Joint `X^k` Reciprocity × Primorial Contributor × `#024` `x^2`-Absorber Horizon:**
   - Unifies `G2.41b`'s `X^k` multiplicity ceiling (`x < (z + 1)^k ⇒ Ω(x) < k`) with `korialPrimeProd`
     (`x < korialPrimeProd m (r + 1) ⇒ x.primeFactors.card ≤ r`) and `#024` `A_sq * T^2 = x`.
4. **All-`k` Exact Zero-Slack Primorial Inclusion–Exclusion & Disjoint LPF Partition:**
   - Generalized `B < korialPrimeProd m (K + 1)` zero-slack prime-count inclusion–exclusion across
     `1 ≤ |U| ≤ K` active prime subsets `U ⊆ Q_act`, plus disjoint `minFac` composite ownership.
-/

-- ============================================================================
-- Section 1: Primorial `P_k#` & Rough `K`-orial Definitions and Surjectivity
-- ============================================================================

/-- Canonical `k`-th primorial `P_k# = ∏_{j < k} nativePrimeAt j` via `#151` (`P_0# = 1, P_4# = 210`). -/
def primorialProd (k : ℕ) : ℕ :=
  ∏ j ∈ Finset.range k, nativePrimeAt j

/-- Shifted rough `K`-orial product of `k` consecutive primes starting at `nativePrimeAt m`. -/
def korialPrimeProd (m k : ℕ) : ℕ :=
  ∏ j ∈ Finset.range k, nativePrimeAt (m + j)

theorem primorialProd_eq_primorialAnchor_prod (k : ℕ) :
    primorialProd k = primorialAnchor.prod k := by
  induction k with
  | zero => simp [primorialProd, Topologies.EuclideanFractionSignatures.AnchorSeq.prod]
  | succ k ih =>
    unfold primorialAnchor at ih ⊢
    rw [primorialProd, Finset.prod_range_succ, ← primorialProd, ih,
      fp_ef01_primorialAnchor_prod_step]

theorem nativePrimeAt_zero : nativePrimeAt 0 = 2 := rfl
theorem nativePrimeAt_one : nativePrimeAt 1 = 3 := rfl
theorem nativePrimeAt_two : nativePrimeAt 2 = 5 := rfl

theorem nativePrimeAt_three : nativePrimeAt 3 = 7 := by
  change FlickerWaveform.NumberLine_ObstructionDensity_Bisection.stageMaxPrime 4 = 7
  change FlickerWaveform.NumberLine_ObstructionDensity_Bisection.stageNextPrime 3 = 7
  have hpr7 : Nat.Prime 7 := by norm_num
  have hle : FlickerWaveform.NumberLine_ObstructionDensity_Bisection.stageNextPrime 3 ≤ 7 := by
    have hcov := (FlickerWaveform.NumberLine_ObstructionDensity_Bisection.stagePrimeList_sound_and_inStageCoset_laws
      (s := 3) (n := 7) (by norm_num)).2.2.1 hpr7
    rcases hcov with ⟨hle5, _⟩ | ⟨_, hcop⟩
    · change 7 ≤ 5 at hle5; lia
    · exact FlickerWaveform.NumberLine_ObstructionDensity_Bisection.rough_prime_divisor_ge_q1
        (by norm_num) hcop hpr7 (dvd_refl 7)
  have hge : 7 ≤ FlickerWaveform.NumberLine_ObstructionDensity_Bisection.stageNextPrime 3 := by
    have hpr := (FlickerWaveform.NumberLine_ObstructionDensity_Bisection.stagePrimeList_sound_and_inStageCoset_laws
      (s := 3) (n := 2) (by norm_num)).2.1
    have hlt : 5 < FlickerWaveform.NumberLine_ObstructionDensity_Bisection.stageNextPrime 3 :=
      nativePrimeAt_strictMono (i := 2) (j := 3) (by norm_num)
    by_contra hlt7
    have h6eq : FlickerWaveform.NumberLine_ObstructionDensity_Bisection.stageNextPrime 3 = 6 := by lia
    have h6 : ¬ Nat.Prime 6 := by norm_num
    exact h6 (h6eq ▸ hpr)
  exact le_antisymm hle hge

theorem primorialProd_four_eq_210 : primorialProd 4 = 210 := by
  have h1 : primorialProd 4 =
      nativePrimeAt 0 * nativePrimeAt 1 * nativePrimeAt 2 * nativePrimeAt 3 := by
    unfold primorialProd
    rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ,
      Finset.prod_range_one]
  rw [h1, nativePrimeAt_zero, nativePrimeAt_one, nativePrimeAt_two, nativePrimeAt_three]

private theorem add_two_le_nativePrimeAt : ∀ j : ℕ, j + 2 ≤ nativePrimeAt j
  | 0 => by rw [nativePrimeAt_zero]
  | j + 1 =>
    have ih := add_two_le_nativePrimeAt j
    have hlt : nativePrimeAt j < nativePrimeAt (j + 1) :=
      nativePrimeAt_strictMono (Nat.lt_succ_self j)
    by lia

/-- Every prime `p` appears at a unique index `j` in `nativePrimeAt` (`#039` / `#151`). -/
theorem nativePrimeAt_surj_prime {p : ℕ} (hp : Nat.Prime p) :
    ∃ j : ℕ, nativePrimeAt j = p := by
  let P : ℕ → Prop := fun j => p ≤ nativePrimeAt j
  have hex : ∃ j : ℕ, P j := ⟨p, le_trans (by lia) (add_two_le_nativePrimeAt p)⟩
  cases hj_eq : Nat.find hex with
  | zero =>
    have hj_le : p ≤ nativePrimeAt (Nat.find hex) := Nat.find_spec hex
    rw [hj_eq, nativePrimeAt_zero] at hj_le
    exact ⟨0, by rw [nativePrimeAt_zero]; exact le_antisymm hp.two_le hj_le⟩
  | succ k =>
    have hj_le : p ≤ nativePrimeAt (Nat.find hex) := Nat.find_spec hex
    have hk_lt : nativePrimeAt k < p := Nat.lt_of_not_ge (Nat.find_min hex (hj_eq ▸ Nat.lt_succ_self k))
    have hcop : Nat.Coprime p (FlickerWaveform.NumberLine_ObstructionDensity_Bisection.stagePrimorial (k + 1)) := by
      refine hp.coprime_iff_not_dvd.mpr fun hdvd => ?_
      have hst := (FlickerWaveform.NumberLine_ObstructionDensity_Bisection.stagePrimeList_sound_and_inStageCoset_laws
        (s := k + 1) (n := p) (Nat.succ_pos k)).2.2.1 hp
      rcases hst with ⟨hle_max, _⟩ | ⟨_, hcop'⟩
      · have : p ≤ nativePrimeAt k := hle_max
        lia
      · exact hp.not_dvd_one (hcop'.gcd_eq_one ▸ Nat.dvd_gcd (dvd_refl p) hdvd)
    have hge_next : nativePrimeAt (k + 1) ≤ p :=
      FlickerWaveform.NumberLine_ObstructionDensity_Bisection.rough_prime_divisor_ge_q1
        (Nat.succ_pos k) hcop hp (dvd_refl p)
    exact ⟨k + 1, le_antisymm hge_next (hj_eq ▸ hj_le)⟩

private theorem nativePrimeAt_mono : ∀ {i j : ℕ}, i ≤ j → nativePrimeAt i ≤ nativePrimeAt j :=
  fun hij => (lt_or_eq_of_le hij).elim (fun h => (nativePrimeAt_strictMono h).le) (fun h => h ▸ le_rfl)

-- ============================================================================
-- Section 2: Squarefree, `IsPurePk`, and Minimal-Contributor Primorial Bounds
-- ============================================================================

private theorem squarefree_range_prime_prod (f : ℕ → ℕ)
    (hf_pr : ∀ j, (f j).Prime) (hf_inj : Function.Injective f) (m k : ℕ) :
    Squarefree (∏ j ∈ Finset.range k, f (m + j)) ∧
    (∏ j ∈ Finset.range k, f (m + j)).primeFactors.card = k ∧
    (∀ p, p ∈ (∏ j ∈ Finset.range k, f (m + j)).primeFactors ↔ ∃ j < k, f (m + j) = p) := by
  induction k with
  | zero => refine ⟨by simp, by simp, fun p => by simp⟩
  | succ k ih =>
    obtain ⟨ih_sq, ih_card, ih_mem⟩ := ih
    rw [Finset.prod_range_succ]
    set P := ∏ j ∈ Finset.range k, f (m + j)
    set q := f (m + k)
    have hq : q.Prime := hf_pr (m + k)
    have hP0 : P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => (hf_pr (m + j)).ne_zero
    have hq_not_P : ¬ (q ∣ P) := by
      intro hdvd
      have hmem : q ∈ P.primeFactors := Nat.mem_primeFactors.mpr ⟨hq, hdvd, hP0⟩
      obtain ⟨j, hj_lt, hj_eq⟩ := (ih_mem q).mp hmem
      have heq_idx : m + j = m + k := hf_inj hj_eq
      lia
    have hcop : Nat.Coprime P q := (hq.coprime_iff_not_dvd.mpr hq_not_P).symm
    have hsq_pq : Squarefree (P * q) := (Nat.squarefree_mul hcop).mpr ⟨ih_sq, hq.squarefree⟩
    have hpf_eq : (P * q).primeFactors = insert q P.primeFactors := by
      rw [Nat.primeFactors_mul hP0 hq.ne_zero, hq.primeFactors, Finset.union_comm]
      exact Finset.singleton_union q P.primeFactors
    have hq_not_pf : q ∉ P.primeFactors := fun h => hq_not_P (Nat.dvd_of_mem_primeFactors h)
    refine ⟨hsq_pq, ?_, fun p => ?_⟩
    · rw [hpf_eq, Finset.card_insert_of_notMem hq_not_pf, ih_card]
    · rw [hpf_eq, Finset.mem_insert, ih_mem p]
      constructor
      · rintro (rfl | ⟨j, hj, rfl⟩)
        · exact ⟨k, Nat.lt_succ_self k, rfl⟩
        · exact ⟨j, Nat.lt_succ_of_lt hj, rfl⟩
      · rintro ⟨j, hj, rfl⟩
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt | heq
        · exact Or.inr ⟨j, hlt, rfl⟩
        · exact Or.inl (by rw [heq])

theorem isPurePk_iff_squarefree_and_card {k n : ℕ} (hn : 1 ≤ n) :
    IsPurePk k n ↔ Squarefree n ∧ n.primeFactors.card = k := by
  have hS_eq : primeSupportFinset n = n.primeFactors := by
    ext p; rw [primeSupportFinset, mem_primeDivisorSupport_iff hn]
    exact ⟨fun ⟨hp, hd⟩ => Nat.mem_primeFactors.mpr ⟨hp, hd, by lia⟩,
      fun h => ⟨Nat.prime_of_mem_primeFactors h, Nat.dvd_of_mem_primeFactors h⟩⟩
  constructor
  · rintro ⟨_, hk, hj, hl⟩
    have hsqf : Squarefree n := by
      rw [Nat.squarefree_iff_factorization_le_one (by lia)]
      intro p
      by_cases hp : p ∈ primeSupportFinset n
      · have hp_pr : p.Prime := (mem_primeDivisorSupport_iff hn).mp hp |>.1
        have he := (eDepthExec_spec hn hp_pr.two_le).1
        have hndvd := (eDepthExec_spec hn hp_pr.two_le).2
        have he_fac : eDepthExec n p = n.factorization p := by
          apply le_antisymm
          · exact (hp_pr.pow_dvd_iff_le_factorization (by lia)).mp he
          · by_contra hlt
            exact hndvd (Nat.pow_dvd_pow p (Nat.lt_of_not_ge hlt) |>.trans (Nat.ordProj_dvd n p))
        have hsq0 : sqInd (eDepthExec n p) = 0 := by
          by_contra hne
          have hpos : 0 < (indexedRSC5Of n).j :=
            lt_of_lt_of_le (Nat.pos_of_ne_zero hne)
              (Finset.single_le_sum (f := fun q => sqInd (eDepthExec n q)) (fun _ _ => Nat.zero_le _) hp)
          lia
        have hcb0 : cbExp (eDepthExec n p) = 0 := by
          by_contra hne
          have hpos : 0 < (indexedRSC5Of n).ell :=
            lt_of_lt_of_le (Nat.pos_of_ne_zero hne)
              (Finset.single_le_sum (f := fun q => cbExp (eDepthExec n q)) (fun _ _ => Nat.zero_le _) hp)
          lia
        have hle1 : eDepthExec n p < 2 := by
          by_contra hge
          have h2 : 2 ≤ eDepthExec n p := Nat.le_of_not_lt hge
          have h1 : sqInd (eDepthExec n p) = 1 := by
            have hdiv : 1 ≤ eDepthExec n p / 2 := Nat.div_pos h2 (by norm_num)
            simp only [sqInd, sqExp, Topologies.Domains.NaturalNumbers.natMin]
            lia
          lia
        lia
      · by_cases hp_pr : p.Prime
        · have hndvd : ¬ p ∣ n := fun hd => hp ((mem_primeDivisorSupport_iff hn).mpr ⟨hp_pr, hd⟩)
          rw [Nat.factorization_eq_zero_of_not_dvd hndvd]; norm_num
        · rw [Nat.factorization_eq_zero_of_not_prime n hp_pr]; norm_num
    have hsm : Topologies.Domains.ExactExponentDomains_PrimeEx.smallOmega n = k := by
      have hcon := indexedRSC5_omega_and_bigOmega_conservation hn
      have hs0 : (indexedRSC5Of n).s = 0 := by have := hcon.1; lia
      have hj0 : (indexedRSC5Of n).j0 = 0 := by rw [hcon.2.2.1]; lia
      have ho := hcon.2.2.2.2.1
      lia
    exact ⟨hsqf, by rw [← hS_eq]; exact hsm⟩
  · rintro ⟨hsqf, hcard⟩
    have he1 : ∀ p ∈ primeSupportFinset n, eDepthExec n p = 1 := fun p hp => by
      have ⟨hp_pr, hp_dvd⟩ := (mem_primeDivisorSupport_iff hn).mp hp
      have he_dvd := (eDepthExec_spec hn hp_pr.two_le).1
      have he_ndvd := (eDepthExec_spec hn hp_pr.two_le).2
      have hge1 : 1 ≤ eDepthExec n p := by
        by_contra hlt
        have he0 : eDepthExec n p = 0 := by lia
        rw [he0, zero_add, pow_one] at he_ndvd
        exact he_ndvd hp_dvd
      have hle1 : eDepthExec n p ≤ 1 := by
        by_contra hgt
        have hp2 : p ^ 2 ∣ n := (Nat.pow_dvd_pow p (by lia)).trans he_dvd
        exact hp_pr.ne_one (Nat.isUnit_iff.mp (hsqf p (by rwa [sq] at hp2)))
      exact le_antisymm hle1 hge1
    refine ⟨hn, ?_, ?_, ?_⟩
    · simp only [indexedRSC5Of]
      have hlin1 : linExp 1 = 1 := rfl
      rw [Finset.sum_congr rfl fun p hp => by rw [he1 p hp, hlin1],
        Finset.sum_const, smul_eq_mul, mul_one, hS_eq, hcard]
    · simp only [indexedRSC5Of]
      exact Finset.sum_eq_zero fun p hp => by rw [he1 p hp]; rfl
    · simp only [indexedRSC5Of]
      exact Finset.sum_eq_zero fun p hp => by rw [he1 p hp]; rfl

private noncomputable def idxOfNat (p : ℕ) : ℕ :=
  if hp : p.Prime then Classical.choose (nativePrimeAt_surj_prime hp) else 0

private lemma nativePrimeAt_idxOfNat {p : ℕ} (hp : p.Prime) :
    nativePrimeAt (idxOfNat p) = p := by
  unfold idxOfNat
  simp only [hp, ↓reduceDIte]
  exact Classical.choose_spec (nativePrimeAt_surj_prime hp)

private lemma idxOfNat_injOn_primes {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (heq : idxOfNat p = idxOfNat q) : p = q := by
  have h1 := nativePrimeAt_idxOfNat hp
  have h2 := nativePrimeAt_idxOfNat hq
  rw [heq] at h1
  exact h1.symm.trans h2

private theorem prod_k_primes_ge_korial (m : ℕ) :
    ∀ k (S : Finset ℕ), (∀ p ∈ S, Nat.Prime p ∧ nativePrimeAt m ≤ p) →
      S.card = k → korialPrimeProd m k ≤ ∏ p ∈ S, p := by
  intro k
  induction k with
  | zero =>
    intro S _ hcard
    rw [Finset.card_eq_zero.mp hcard]; simp [korialPrimeProd]
  | succ k ih =>
    intro S hS hcard
    have hS_ne : S.Nonempty := Finset.card_pos.mp (by rw [hcard]; exact Nat.succ_pos k)
    set q_max := S.max' hS_ne
    have hq_mem : q_max ∈ S := Finset.max'_mem S hS_ne
    have hq_pr : Nat.Prime q_max := (hS q_max hq_mem).1
    have hq_ge : nativePrimeAt m ≤ q_max := (hS q_max hq_mem).2
    set S' := S.erase q_max
    have hS'_card : S'.card = k := by
      rw [Finset.card_erase_of_mem hq_mem, hcard, Nat.add_sub_cancel]
    have hS'_spec : ∀ p ∈ S', Nat.Prime p ∧ nativePrimeAt m ≤ p :=
      fun p hp => hS p (Finset.mem_of_mem_erase hp)
    have ih_prod : korialPrimeProd m k ≤ ∏ p ∈ S', p := ih S' hS'_spec hS'_card
    set j := idxOfNat q_max
    have hj_eq : nativePrimeAt j = q_max := nativePrimeAt_idxOfNat hq_pr
    have hm_le_j : m ≤ j := by
      by_contra hlt
      have hlt' := nativePrimeAt_strictMono (Nat.lt_of_not_ge hlt)
      rw [hj_eq] at hlt'
      lia
    have himg_sub : S'.image idxOfNat ⊆ Finset.Ico m j := by
      intro i hi
      obtain ⟨p, hpS', rfl⟩ := Finset.mem_image.mp hi
      have hp_pr : p.Prime := (hS'_spec p hpS').1
      have hp_ge : nativePrimeAt m ≤ p := (hS'_spec p hpS').2
      have hp_lt_q : p < q_max :=
        lt_of_le_of_ne (Finset.le_max' S p (Finset.mem_of_mem_erase hpS'))
          (Finset.ne_of_mem_erase hpS')
      have hp_eq : nativePrimeAt (idxOfNat p) = p := nativePrimeAt_idxOfNat hp_pr
      have hm_le_i : m ≤ idxOfNat p := by
        by_contra hlt
        have hlt' := nativePrimeAt_strictMono (Nat.lt_of_not_ge hlt)
        rw [hp_eq] at hlt'; lia
      have hi_lt_j : idxOfNat p < j := by
        by_contra hge
        have hle := nativePrimeAt_mono (Nat.le_of_not_gt hge)
        rw [hp_eq, hj_eq] at hle; lia
      exact Finset.mem_Ico.mpr ⟨hm_le_i, hi_lt_j⟩
    have himg_card : (S'.image idxOfNat).card = S'.card :=
      Finset.card_image_of_injOn fun p hp q hq heq =>
        idxOfNat_injOn_primes (hS'_spec p hp).1 (hS'_spec q hq).1 heq
    have hk_le_sub : k ≤ j - m := by
      calc k = S'.card := hS'_card.symm
        _ = (S'.image idxOfNat).card := himg_card.symm
        _ ≤ (Finset.Ico m j).card := Finset.card_le_card himg_sub
        _ = j - m := Nat.card_Ico m j
    have hmk_le_j : m + k ≤ j := by lia
    have hq_next_le : nativePrimeAt (m + k) ≤ q_max := by
      rw [← hj_eq]; exact nativePrimeAt_mono hmk_le_j
    have hprod_split : ∏ p ∈ S, p = (∏ p ∈ S', p) * q_max := by
      rw [← Finset.insert_erase hq_mem, Finset.prod_insert (Finset.notMem_erase q_max S)]
      ring
    rw [korialPrimeProd, Finset.prod_range_succ, ← korialPrimeProd, hprod_split]
    exact Nat.mul_le_mul ih_prod hq_next_le

private theorem prime_not_dvd_prod_mem {a : ℕ} (ha : Nat.Prime a)
    (T : Finset ℕ) (hT : ∀ b ∈ T, Nat.Prime b ∧ a ≠ b) : ¬ a ∣ ∏ b ∈ T, b := by
  induction T using Finset.induction_on with
  | empty => simp [ha.ne_one]
  | @insert b V hb ih =>
    rw [Finset.prod_insert hb]
    intro hd
    rcases ha.dvd_mul.mp hd with hab | hV
    · have ⟨hb_pr, hne⟩ := hT b (Finset.mem_insert_self b V)
      exact hne ((Nat.prime_dvd_prime_iff_eq ha hb_pr).mp hab)
    · exact ih (fun c hc => hT c (Finset.mem_insert_of_mem hc)) hV

private theorem prod_subset_primeFactors_dvd {S : Finset ℕ} {n : ℕ}
    (hn : 1 ≤ n) (hS : S ⊆ n.primeFactors) : (∏ p ∈ S, p) ∣ n := by
  have hn0 : n ≠ 0 := by lia
  clear hn
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a T ha ih =>
    rw [Finset.prod_insert ha]
    have ha_pr : Nat.Prime a := Nat.prime_of_mem_primeFactors (hS (Finset.mem_insert_self a T))
    have ha_dvd : a ∣ n := Nat.dvd_of_mem_primeFactors (hS (Finset.mem_insert_self a T))
    have hT_dvd : (∏ p ∈ T, p) ∣ n := ih (fun x hx => hS (Finset.mem_insert_of_mem hx))
    have ha_not_T : ¬ a ∣ ∏ p ∈ T, p := prime_not_dvd_prod_mem ha_pr T fun b hb =>
      ⟨Nat.prime_of_mem_primeFactors (hS (Finset.mem_insert_of_mem hb)), fun h => ha (h ▸ hb)⟩
    exact (ha_pr.coprime_iff_not_dvd.mpr ha_not_T).mul_dvd_of_dvd_of_dvd ha_dvd hT_dvd

/-- **`G2.49.1` (Exact Rough `K`-orial First-`P-k` & Contributor-Count Bound):**
    On `(nativePrimeAt m)`-rough integers (`∀ p ∈ n.primeFactors, nativePrimeAt m ≤ p`),
    `korialPrimeProd m k` is `Squarefree`, `IsPurePk k`, and is the EXACT minimum `n` with `≥ k`
    distinct prime contributors; hence every rough `n < korialPrimeProd m (k + 1)` has `≤ k` contributors. -/
theorem korial_rough_first_Pk_and_omega_bound (m k : ℕ) :
    Squarefree (korialPrimeProd m k) ∧
    (korialPrimeProd m k).primeFactors.card = k ∧
    IsPurePk k (korialPrimeProd m k) ∧
    (∀ n : ℕ, 1 ≤ n → (∀ p ∈ n.primeFactors, nativePrimeAt m ≤ p) →
      (k ≤ n.primeFactors.card → korialPrimeProd m k ≤ n) ∧
      (n < korialPrimeProd m (k + 1) → n.primeFactors.card ≤ k)) := by
  have hsq := squarefree_range_prime_prod nativePrimeAt nativePrimeAt_prime
    (fun {a b} hab => by
      rcases lt_trichotomy a b with hlt | rfl | hgt
      · exact absurd hab (Nat.ne_of_lt (nativePrimeAt_strictMono hlt))
      · rfl
      · exact absurd hab.symm (Nat.ne_of_lt (nativePrimeAt_strictMono hgt))) m k
  have hpos : 1 ≤ korialPrimeProd m k :=
    Finset.prod_pos fun j _ => (nativePrimeAt_prime (m + j)).pos
  refine ⟨hsq.1, hsq.2.1, (isPurePk_iff_squarefree_and_card hpos).mpr ⟨hsq.1, hsq.2.1⟩, fun n hn hm => ?_⟩
  have hge_of_le : ∀ r, r ≤ n.primeFactors.card → korialPrimeProd m r ≤ n := by
    intro r hr
    obtain ⟨S, hSn, hScard⟩ := Finset.exists_subset_card_eq hr
    have hS_spec : ∀ p ∈ S, Nat.Prime p ∧ nativePrimeAt m ≤ p :=
      fun p hp => ⟨Nat.prime_of_mem_primeFactors (hSn hp), hm p (hSn hp)⟩
    have hkor := prod_k_primes_ge_korial m r S hS_spec hScard
    have hdvd : (∏ p ∈ S, p) ∣ n := prod_subset_primeFactors_dvd hn hSn
    exact le_trans hkor (Nat.le_of_dvd hn hdvd)
  refine ⟨hge_of_le k, fun hlt => ?_⟩
  by_contra hgt
  have hge := hge_of_le (k + 1) (Nat.lt_of_not_le hgt)
  lia

/-- **`G2.49.2` (Primorial `P_k#` Exact First-`P-k` & Unconditional Distinct-Contributor Ceiling):**
    `primorialProd k = P_k#` is `Squarefree`, `IsPurePk k (P_k#)`, `P_4# = 210`, every `n ≥ 1` with
    `≥ k` distinct prime divisors satisfies `P_k# ≤ n`, and every `1 ≤ n < P_{k+1}#` has `≤ k` distinct primes. -/
theorem primorial_is_first_Pk_and_omega_bound (k : ℕ) :
    Squarefree (primorialProd k) ∧
    (primorialProd k).primeFactors.card = k ∧
    IsPurePk k (primorialProd k) ∧
    (∀ n : ℕ, 1 ≤ n →
      (k ≤ n.primeFactors.card → primorialProd k ≤ n) ∧
      (n < primorialProd (k + 1) → n.primeFactors.card ≤ k)) := by
  have hkor := korial_rough_first_Pk_and_omega_bound 0 k
  have hEq : ∀ r, primorialProd r = korialPrimeProd 0 r := fun r => by
    unfold primorialProd korialPrimeProd; simp only [zero_add]
  rw [← hEq k, ← hEq (k + 1)] at hkor
  refine ⟨hkor.1, hkor.2.1, hkor.2.2.1, fun n hn => ?_⟩
  exact hkor.2.2.2 n hn fun p hp => by
    rw [nativePrimeAt_zero]; exact (Nat.prime_of_mem_primeFactors hp).two_le

-- ============================================================================
-- Section 3: Joint `X^k` Reciprocity × Primorial Contributor × `#024` Absorber
-- ============================================================================

/-- **`G2.49.3` (Joint `X^k` Reciprocity × Rough `K`-orial Contributor × `#024` `x^2`-Absorber Horizon):**
    Unifies `G2.41b`'s `X^k` multiplicity bound (`x < (z+1)^k ⇒ Ω(x) < k`), `korialPrimeProd`
    distinct-contributor bound (`x < korialPrimeProd m (r+1) ⇒ x.primeFactors.card ≤ r`), and
    `#024` `A_sq * T^2 = x` decomposition on any `z`-rough carrier with `z ≥ nativePrimeAt m - 1`. -/
theorem joint_Xk_reciprocity_primorial_and_squareAbsorber_horizon
    {k m r z x : ℕ} (hx : 1 ≤ x)
    (hrough : isRough z x) (hz : nativePrimeAt m ≤ z + 1)
    (h_rec_k : x < (z + 1) ^ k) (h_kor_r : x < korialPrimeProd m (r + 1)) :
    let Omega := x.factorization.sum (fun _ e => e)
    let A_sq := sqFreePart x
    let T := sqRootPart x
    Omega < k ∧
    (∀ p : ℕ, x.factorization p < k) ∧
    x.primeFactors.card ≤ r ∧
    A_sq * T ^ 2 = x ∧
    Squarefree A_sq ∧
    A_sq.primeFactors.card ≤ r ∧
    T.primeFactors.card ≤ r ∧
    (let p3 := fromSquareAbsorberPair A_sq T; toSquareAbsorberPair p3.1 p3.2.1 p3.2.2 = (A_sq, T)) := by
  have hXk := all_k_reciprocity_multiplicity_and_depth_lt hx hrough h_rec_k
  have hm_rough : ∀ p ∈ x.primeFactors, nativePrimeAt m ≤ p := fun p hp => by
    have hp_pr := Nat.prime_of_mem_primeFactors hp
    have hp_dvd := Nat.dvd_of_mem_primeFactors hp
    have hgt : z < p := by by_contra hle; exact hrough p hp_pr (Nat.le_of_not_lt hle) hp_dvd
    lia
  have hkor := ((korial_rough_first_Pk_and_omega_bound m r).2.2.2 x hx hm_rough).2 h_kor_r
  obtain ⟨hDT2, hsqA, _⟩ := canonical_DT2_eq_and_squarefree hx
  have hx0 : x ≠ 0 := by lia
  have hA_sub : (sqFreePart x).primeFactors ⊆ x.primeFactors := by
    intro p hp
    exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,
      dvd_trans (Nat.dvd_of_mem_primeFactors hp) ⟨(sqRootPart x) ^ 2, hDT2.symm⟩, hx0⟩
  have hT_sub : (sqRootPart x).primeFactors ⊆ x.primeFactors := by
    intro p hp
    have hp_pr := Nat.prime_of_mem_primeFactors hp
    have hp_T : p ∣ sqRootPart x := Nat.dvd_of_mem_primeFactors hp
    have hmul_T : sqRootPart x ∣ x := ⟨sqFreePart x * sqRootPart x, by
      calc x = sqFreePart x * sqRootPart x ^ 2 := hDT2.symm
        _ = sqRootPart x * (sqFreePart x * sqRootPart x) := by ring⟩
    exact Nat.mem_primeFactors.mpr ⟨hp_pr, dvd_trans hp_T hmul_T, hx0⟩
  have hround : let p3 := fromSquareAbsorberPair (sqFreePart x) (sqRootPart x)
      toSquareAbsorberPair p3.1 p3.2.1 p3.2.2 = (sqFreePart x, sqRootPart x) := by
    dsimp only; unfold fromSquareAbsorberPair toSquareAbsorberPair
    ext <;> exact Nat.div_mul_cancel (by first | exact Nat.gcd_dvd_right _ _ | exact Nat.gcd_dvd_left _ _)
  exact ⟨hXk.2.1, hXk.2.2, hkor, hDT2, hsqA,
    le_trans (Finset.card_le_card hA_sub) hkor, le_trans (Finset.card_le_card hT_sub) hkor, hround⟩

-- ============================================================================
-- Section 4: All-`k` Exact Zero-Slack Primorial Inclusion–Exclusion & LPF
-- ============================================================================

private lemma alternating_binom_cancel_sum (A : Finset ℕ) (K : ℕ)
    (hAne : A.Nonempty) (hcK : A.card ≤ K) :
    ∑ U ∈ A.powerset.filter (fun U => 1 ≤ U.card ∧ U.card ≤ K), (-1 : ℤ) ^ (U.card - 1) = 1 := by
  have hsub_all : A.powerset.filter (fun U => 1 ≤ U.card ∧ U.card ≤ K) = A.powerset.erase ∅ := by
    ext U; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_erase]
    constructor
    · rintro ⟨hUA, hc1, _⟩; exact ⟨fun h => by subst h; simp at hc1, hUA⟩
    · rintro ⟨hne, hUA⟩
      have hc1 : 1 ≤ U.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne)
      exact ⟨hUA, hc1, le_trans (Finset.card_le_card hUA) hcK⟩
  rw [hsub_all]
  have hzero := Finset.sum_pow_mul_eq_add_pow (-1 : ℤ) (1 : ℤ) A
  have hsum0 : ∑ U ∈ A.powerset, (-1 : ℤ) ^ U.card = 0 := by
    have h1 : (-1 + 1 : ℤ) ^ A.card = 0 := by simp [hAne.card_pos.ne']
    have hcon : ∑ U ∈ A.powerset, (-1 : ℤ) ^ U.card * (1 : ℤ) ^ (A.card - U.card) =
        ∑ U ∈ A.powerset, (-1 : ℤ) ^ U.card :=
      Finset.sum_congr rfl fun U _ => by simp
    rw [← hcon, hzero]; exact h1
  have hsplit := Finset.add_sum_erase A.powerset (fun U => (-1 : ℤ) ^ U.card) (Finset.empty_mem_powerset A)
  have he_sum : ∑ U ∈ A.powerset.erase ∅, (-1 : ℤ) ^ U.card = -1 := by
    simp only [Finset.card_empty, pow_zero] at hsplit; linarith
  have hneg : ∑ U ∈ A.powerset.erase ∅, (-1 : ℤ) ^ (U.card - 1) =
      -(∑ U ∈ A.powerset.erase ∅, (-1 : ℤ) ^ U.card) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun U hU => ?_
    have hc1 : 1 ≤ U.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hU).1)
    rw [show U.card = (U.card - 1) + 1 from (Nat.sub_add_cancel hc1).symm, pow_succ]
    have hsub : (U.card - 1 + 1) - 1 = U.card - 1 := Nat.add_sub_cancel _ 1
    rw [hsub]; ring
  rw [hneg, he_sum]; norm_num

/-- **Rough-Carrier `K`-orial Cardinality Discharge:**
    Any `(nativePrimeAt m)`-rough `n ∈ [1, B]` with `B < korialPrimeProd m (K + 1)` has
    at most `K` distinct prime divisors in ANY prime set `Q_act`. -/
theorem rough_mem_card_filter_le_korial {m K B n : ℕ} (Q_act : Finset ℕ)
    (hQ : ∀ q ∈ Q_act, Nat.Prime q) (hn1 : 1 ≤ n) (hnB : n ≤ B)
    (hB_lt : B < korialPrimeProd m (K + 1))
    (hm_rough : ∀ p ∈ n.primeFactors, nativePrimeAt m ≤ p) :
    (Q_act.filter (· ∣ n)).card ≤ K := by
  have hsub : Q_act.filter (· ∣ n) ⊆ n.primeFactors := fun q hq => by
    obtain ⟨hqQ, hqn⟩ := Finset.mem_filter.mp hq
    exact Nat.mem_primeFactors.mpr ⟨hQ q hqQ, hqn, by lia⟩
  have hle_pf := ((korial_rough_first_Pk_and_omega_bound m K).2.2.2 n hn1 hm_rough).2 (lt_of_le_of_lt hnB hB_lt)
  exact le_trans (Finset.card_le_card hsub) hle_pf

/-- **`G2.49.4` (All-`k` Exact Zero-Slack Primorial Inclusion–Exclusion & Disjoint LPF Partition):**
    On any active prime bank `Q_act` and rough carrier `T` where every composite has between `1` and `K`
    distinct prime divisors in `Q_act` (supplied automatically by `rough_mem_card_filter_le_korial` when
    `B < korialPrimeProd m (K + 1)`):
    1. **Exact Zero-Slack All-`k` Formula:**
       `|T ∩ ℙ| = |T| - ∑_{U ⊆ Q_act, 1 ≤ |U| ≤ K} (-1)^{|U|-1} |{n ∈ T : (∏ q ∈ U, q) ∣ n}|`.
    2. **Disjoint LPF Partition:** `|T ∩ Comp| = ∑_{q ∈ Q_act} |{n ∈ T : ¬ n.Prime ∧ n.minFac = q}|`. -/
theorem all_k_exact_zero_slack_primorial_inclusion_exclusion
    (T Q_act : Finset ℕ) (K : ℕ)
    (hQ : ∀ q ∈ Q_act, Nat.Prime q)
    (_hT2 : ∀ n ∈ T, 2 ≤ n)
    (hPrime_iff : ∀ n ∈ T, Nat.Prime n ↔ (Q_act.filter (· ∣ n)).card = 0)
    (hCard_le : ∀ n ∈ T, (Q_act.filter (· ∣ n)).card ≤ K)
    (hLPF : ∀ n ∈ T, ¬ Nat.Prime n → n.minFac ∈ Q_act) :
    ((T.filter Nat.Prime).card : ℤ) =
      (T.card : ℤ) -
        ∑ U ∈ Q_act.powerset.filter (fun U => 1 ≤ U.card ∧ U.card ≤ K),
          (-1 : ℤ) ^ (U.card - 1) * ((T.filter (fun n => (∏ q ∈ U, q) ∣ n)).card : ℤ) ∧
    (T.filter (fun n => ¬ Nat.Prime n)).card =
      ∑ q ∈ Q_act, (T.filter (fun n => ¬ Nat.Prime n ∧ n.minFac = q)).card := by
  let Uset := Q_act.powerset.filter (fun U => 1 ≤ U.card ∧ U.card ≤ K)
  have hdvd_prod_iff : ∀ U ∈ Uset, ∀ n ∈ T,
      ((∏ q ∈ U, q) ∣ n ↔ U ⊆ Q_act.filter (· ∣ n)) := fun U hU n _ => by
    have hUS := Finset.mem_powerset.mp (Finset.mem_filter.mp hU).1
    constructor
    · intro hd q hqU
      exact Finset.mem_filter.mpr ⟨hUS hqU, dvd_trans (Finset.dvd_prod_of_mem _ hqU) hd⟩
    · intro hsub
      have hind_dvd : ∀ V : Finset ℕ, V ⊆ Q_act → V ⊆ Q_act.filter (· ∣ n) → (∏ q ∈ V, q) ∣ n := by
        intro V
        induction V using Finset.induction_on with
        | empty => intros; simp
        | @insert a V ha ih =>
          intro hVQ hVn
          rw [Finset.prod_insert ha]
          have ha_pr := hQ a (hVQ (Finset.mem_insert_self a V))
          have ha_dvd := (Finset.mem_filter.mp (hVn (Finset.mem_insert_self a V))).2
          have hV_dvd := ih (Finset.Subset.trans (Finset.subset_insert a V) hVQ)
            (Finset.Subset.trans (Finset.subset_insert a V) hVn)
          have ha_not : ¬ a ∣ ∏ q ∈ V, q := prime_not_dvd_prod_mem ha_pr V fun b hb =>
            ⟨hQ b (hVQ (Finset.mem_insert_of_mem hb)), fun h => ha (h ▸ hb)⟩
          exact (ha_pr.coprime_iff_not_dvd.mpr ha_not).mul_dvd_of_dvd_of_dvd ha_dvd hV_dvd
      exact hind_dvd U hUS hsub
  have hsum_swap :
      (∑ U ∈ Uset, (-1 : ℤ) ^ (U.card - 1) * ((T.filter (fun n => (∏ q ∈ U, q) ∣ n)).card : ℤ)) =
      ∑ n ∈ T, ∑ U ∈ Uset, (if (∏ q ∈ U, q) ∣ n then (-1 : ℤ) ^ (U.card - 1) else 0) := by
    have h1 : ∀ U ∈ Uset, (-1 : ℤ) ^ (U.card - 1) * ((T.filter (fun n => (∏ q ∈ U, q) ∣ n)).card : ℤ) =
        ∑ n ∈ T, (if (∏ q ∈ U, q) ∣ n then (-1 : ℤ) ^ (U.card - 1) else 0) := fun U _ => by
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_comm]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  have hpoint : ∀ n ∈ T,
      (∑ U ∈ Uset, (if (∏ q ∈ U, q) ∣ n then (-1 : ℤ) ^ (U.card - 1) else 0)) =
        if Nat.Prime n then 0 else 1 := fun n hn => by
    set S_n := Q_act.filter (· ∣ n)
    have heq_sub : Uset.filter (fun U => (∏ q ∈ U, q) ∣ n) =
        S_n.powerset.filter (fun U => 1 ≤ U.card ∧ U.card ≤ K) := by
      ext U; simp only [Finset.mem_filter, Uset, Finset.mem_powerset]
      constructor
      · rintro ⟨⟨hUQ, hc1, hcK⟩, hd⟩
        exact ⟨(hdvd_prod_iff U (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hUQ, hc1, hcK⟩) n hn).mp hd, hc1, hcK⟩
      · rintro ⟨hUSn, hc1, hcK⟩
        have hUQ : U ⊆ Q_act := Finset.Subset.trans hUSn (Finset.filter_subset _ _)
        refine ⟨⟨hUQ, hc1, hcK⟩, ?_⟩
        exact (hdvd_prod_iff U (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hUQ, hc1, hcK⟩) n hn).mpr hUSn
    rw [← Finset.sum_filter, heq_sub]
    by_cases hnp : Nat.Prime n
    · have hc0 : S_n.card = 0 := (hPrime_iff n hn).mp hnp
      have hSn_e : S_n = ∅ := Finset.card_eq_zero.mp hc0
      simp only [hnp, ↓reduceIte, hSn_e]
      apply Finset.sum_eq_zero; intro U hU
      obtain ⟨hUe, hc1, _⟩ := Finset.mem_filter.mp hU
      have hU0 := Finset.subset_empty.mp (Finset.mem_powerset.mp hUe)
      subst hU0; simp at hc1
    · have hc_pos : 1 ≤ S_n.card := Nat.pos_of_ne_zero fun h0 => hnp ((hPrime_iff n hn).mpr h0)
      have hSne : S_n.Nonempty := Finset.card_pos.mp hc_pos
      simp only [hnp, ↓reduceIte]
      exact alternating_binom_cancel_sum S_n K hSne (hCard_le n hn)
  refine ⟨?_, ?_⟩
  · rw [hsum_swap, Finset.sum_congr rfl hpoint]
    have hpart := Finset.card_filter_add_card_filter_not (s := T) (p := Nat.Prime)
    have hsum_neg : ∑ n ∈ T, (if Nat.Prime n then (0 : ℤ) else 1) =
        ((T.filter (fun n => ¬ Nat.Prime n)).card : ℤ) := by
      rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hsum_neg]; lia
  · have hmaps : ∀ n ∈ T.filter (fun n => ¬ Nat.Prime n), n.minFac ∈ Q_act := fun n hn => by
      obtain ⟨hnT, hnp⟩ := Finset.mem_filter.mp hn
      exact hLPF n hnT hnp
    have hfib := Finset.card_eq_sum_card_fiberwise hmaps
    rw [hfib]
    refine Finset.sum_congr rfl fun q _ => ?_
    congr 1; ext n; simp only [Finset.mem_filter]; tauto

#print axioms primorialProd_eq_primorialAnchor_prod
#print axioms primorialProd_four_eq_210
#print axioms nativePrimeAt_surj_prime
#print axioms isPurePk_iff_squarefree_and_card
#print axioms korial_rough_first_Pk_and_omega_bound
#print axioms primorial_is_first_Pk_and_omega_bound
#print axioms joint_Xk_reciprocity_primorial_and_squareAbsorber_horizon
#print axioms rough_mem_card_filter_le_korial
#print axioms all_k_exact_zero_slack_primorial_inclusion_exclusion

end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.PrimorialPkLimitsAndAllKReciprocityTower
