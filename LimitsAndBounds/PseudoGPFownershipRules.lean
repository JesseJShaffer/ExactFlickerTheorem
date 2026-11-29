module

public import LimitsAndBounds.GPFownershipRules
public import LimitsAndBounds.PseudoLPFownershipRules

set_option autoImplicit false

namespace ExactFlickerTheorem.LimitsAndBounds.PseudoGPFownershipRules

@[expose] public section

open ExactFlickerTheorem.Topologies.Domains.ExactExponentDomains_PrimeEx
  (eDepthExec bigOmega smallOmega eDepthExec_spec eDepthExec_mul)
open ExactFlickerTheorem.ExactSpecies.PrimeEX.PrimeExDefinitions (sqExp cbExp)
open ExactFlickerTheorem.ExactSpecies.PrimeEX.DehydratingPrimeEx (primeSupportFinset)
open ExactFlickerTheorem.ExactSpecies.RSC_canonicalDefinitions
  (indexedRSC5Of indexedRSC5_omega_and_bigOmega_conservation)
open ExactFlickerTheorem.LimitsAndBounds.GPFownershipRules
  (mem_primeSupportFinset_iff bigOmega_eq_sum smallOmega_eq_card)

def isSinglePrimePowerTower (n : ℕ) : Prop :=
  2 ≤ n ∧ LPFownershipRules.lpfOf n = GPFownershipRules.gpfOf n

/-- **`CR-OWN-002` Bounded Joint `(r, g)` Owner Shell `J_{r, g}(H) = {2 ≤ n ≤ H | lpfOf n = r ∧ gpfOf n = g}`:** -/
def jointOwnerShellFinset (r g H : ℕ) : Finset ℕ :=
  (Finset.Icc 2 H).filter (fun n =>
    LPFownershipRules.lpfOf n = r ∧ GPFownershipRules.gpfOf n = g)

/-- Structural 2-argument integer partition recurrence `partAux n k` = partitions of `n` into parts `≤ k` (`0` decidability tactic). -/
def partAux : ℕ → ℕ → ℕ
  | 0, _ => 1
  | _ + 1, 0 => 0
  | n + 1, k + 1 =>
    partAux (n + 1) k + (if Nat.ble k n then partAux (n - k) (k + 1) else 0)

/-- Constructive integer partition count `partExec b = p(b)` (`partExec 0 = 1`, `partExec 1 = 1`, `partExec 2 = 2`, ...). -/
def partExec (b : ℕ) : ℕ := partAux b b

/-- **`CR-COM-003` Local & Global Construction-History Multiplicity `m(n) = ∏_{p ∣ n} p(b(v_p(n)))` & Surplus `s(n) = m(n) - 1`:** -/
def localHistoryCount (e : ℕ) : ℕ := partExec (sqExp e)

def historyMultiplicity (n : ℕ) : ℕ :=
  ∏ p ∈ primeSupportFinset n, localHistoryCount (eDepthExec n p)

def historySurplus (n : ℕ) : ℕ := historyMultiplicity n - 1

/-- **`CR-HOR-006` Source-Located Alternate-History Minimum Threshold `N_min(r, g | p)` (`r ≤ p ≤ g`):** -/
def altHistoryMinOnset (r g p : ℕ) : ℕ :=
  if r == g then r ^ 4
  else if p == r then (r ^ 4) * g
  else if p == g then r * (g ^ 4)
  else r * (p ^ 4) * g

/-- **`2026-10-19` Note 03/05 §3 Exact `(I, D)` Same-Source vs. Distinct-Source `SQ/C` Pair Counts:** -/
def sqCubeSameAndDistinctCounts (n : ℕ) : ℕ × ℕ :=
  let I_cnt := (indexedRSC5Of n).s
  let A_cnt := ((primeSupportFinset n).filter (fun p => 1 ≤ sqExp (eDepthExec n p))).card
  let C_cnt := (indexedRSC5Of n).ell
  (I_cnt, A_cnt * C_cnt - I_cnt)

theorem isSinglePrimePowerTower_iff_omega_eq_one {n : ℕ} (hn : 2 ≤ n) :
    isSinglePrimePowerTower n ↔
      (let I := indexedRSC5Of n
       I.k + I.j0 + I.ell = 1) := by
  have hn1 : 1 ≤ n := by linarith
  have hom := (indexedRSC5_omega_and_bigOmega_conservation hn1).2.2.2.2.1
  dsimp only; rw [hom, smallOmega_eq_card]
  unfold isSinglePrimePowerTower
  have hlpf_mem : LPFownershipRules.lpfOf n ∈ primeSupportFinset n :=
    (mem_primeSupportFinset_iff hn1).mpr ⟨Nat.minFac_prime (by linarith), Nat.minFac_dvd n⟩
  have hgpf_mem : GPFownershipRules.gpfOf n ∈ primeSupportFinset n :=
    GPFownershipRules.gpfOf_mem_primeSupport hn
  constructor
  · rintro ⟨_, heq⟩
    rw [Finset.card_eq_one]
    refine ⟨LPFownershipRules.lpfOf n, ?_⟩
    ext q; rw [Finset.mem_singleton]
    refine ⟨fun hq => ?_, by rintro rfl; exact hlpf_mem⟩
    have hlo : LPFownershipRules.lpfOf n ≤ q :=
      Nat.minFac_le_of_dvd (((mem_primeSupportFinset_iff hn1).mp hq).1).two_le
        (((mem_primeSupportFinset_iff hn1).mp hq).2)
    have hhi : q ≤ GPFownershipRules.gpfOf n := GPFownershipRules.mem_primeSupport_le_gpfOf hq
    linarith
  · intro hc1
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hc1
    exact ⟨hn, (Finset.mem_singleton.mp (ha ▸ hlpf_mem)).trans (Finset.mem_singleton.mp (ha ▸ hgpf_mem)).symm⟩

theorem lpfOf_lt_gpfOf_of_multiPrime {n : ℕ} (hn : 2 ≤ n)
    (h_multi : 2 ≤ (primeSupportFinset n).card) :
    LPFownershipRules.lpfOf n < GPFownershipRules.gpfOf n := by
  have hn1 : 1 ≤ n := by linarith
  have hlpf_mem : LPFownershipRules.lpfOf n ∈ primeSupportFinset n :=
    (mem_primeSupportFinset_iff hn1).mpr ⟨Nat.minFac_prime (by linarith), Nat.minFac_dvd n⟩
  refine lt_of_le_of_ne (GPFownershipRules.mem_primeSupport_le_gpfOf hlpf_mem) fun heq => ?_
  have h1 := (isSinglePrimePowerTower_iff_omega_eq_one hn).mp ⟨hn, heq⟩
  have hom := (indexedRSC5_omega_and_bigOmega_conservation hn1).2.2.2.2.1
  rw [smallOmega_eq_card] at hom; dsimp only at h1; linarith

private theorem list_prod_map_sort_eq_finset_prod (S : Finset ℕ) (f : ℕ → ℕ) :
    ((S.sort (· ≤ ·)).map f).prod = ∏ p ∈ S, f p := by
  have hperm : Multiset.ofList (S.sort (· ≤ ·)) = S.val := Finset.sort_eq S (· ≤ ·)
  calc ((S.sort (· ≤ ·)).map f).prod
      = ((Multiset.ofList (S.sort (· ≤ ·))).map f).prod := rfl
    _ = (S.val.map f).prod := by rw [hperm]
    _ = ∏ p ∈ S, f p := rfl

/-- **`2026-10-24` §§1–3 `GPFSignature = reverse(LPFSignature)` Symmetry & Joint-Shell Partition (`CR-OWN-002`):** -/
theorem gpfSignature_eq_reverse_lpfSignature_and_joint_partition {n H : ℕ} (hn : 1 ≤ n) :
    GPFownershipRules.gpfSignature n = (LPFownershipRules.lpfSignature n).reverse ∧
    ((LPFownershipRules.lpfSignature n).map (fun pe => pe.1 ^ pe.2)).prod = n ∧
    ((GPFownershipRules.gpfSignature n).map (fun pe => pe.1 ^ pe.2)).prod = n ∧
    (Finset.Icc 2 H).card =
      ∑ r ∈ (Finset.Icc 2 H).filter Nat.Prime,
        ∑ g ∈ (Finset.Icc r H).filter Nat.Prime,
          (jointOwnerShellFinset r g H).card := by
  have hrev : GPFownershipRules.gpfSignature n = (LPFownershipRules.lpfSignature n).reverse := by
    unfold GPFownershipRules.gpfSignature LPFownershipRules.lpfSignature
    exact List.map_reverse
  have hlpf_prod : ((LPFownershipRules.lpfSignature n).map (fun pe => pe.1 ^ pe.2)).prod = n := by
    unfold LPFownershipRules.lpfSignature; rw [List.map_map]
    change (((primeSupportFinset n).sort (· ≤ ·)).map (fun p => p ^ eDepthExec n p)).prod = n
    rw [list_prod_map_sort_eq_finset_prod]
    exact CompositeKnowledgeRules.prod_primePower_eq_self hn
  have hgpf_prod : ((GPFownershipRules.gpfSignature n).map (fun pe => pe.1 ^ pe.2)).prod = n := by
    rw [hrev, List.map_reverse, List.prod_reverse, hlpf_prod]
  refine ⟨hrev, hlpf_prod, hgpf_prod, ?_⟩
  set P_H := (Finset.Icc 2 H).filter Nat.Prime
  have hlpf_in : ∀ m ∈ Finset.Icc 2 H, LPFownershipRules.lpfOf m ∈ P_H := fun m hm => by
    obtain ⟨hm2, hmH⟩ := Finset.mem_Icc.mp hm
    have hp : Nat.Prime (LPFownershipRules.lpfOf m) := Nat.minFac_prime (by linarith)
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.two_le, (Nat.le_of_dvd (by linarith) (Nat.minFac_dvd m)).trans hmH⟩, hp⟩
  rw [Finset.card_eq_sum_card_fiberwise (fun m hm => Finset.mem_coe.mpr (hlpf_in m hm))]
  refine Finset.sum_congr rfl fun r _ => ?_
  have hgpf_in : ∀ m ∈ (Finset.Icc 2 H).filter (fun m => LPFownershipRules.lpfOf m = r),
      GPFownershipRules.gpfOf m ∈ (Finset.Icc r H).filter Nat.Prime := by
    intro m hm
    obtain ⟨hm_icc, hr_eq⟩ := Finset.mem_filter.mp hm
    obtain ⟨hm2, hmH⟩ := Finset.mem_Icc.mp hm_icc
    obtain ⟨hg_pr, hg_dvd, _, _⟩ := GPFownershipRules.gpfOf_prime_and_dvd hm2
    have hle_g : r ≤ GPFownershipRules.gpfOf m := by
      rw [← hr_eq]
      exact GPFownershipRules.mem_primeSupport_le_gpfOf
        ((mem_primeSupportFinset_iff (by linarith)).mpr ⟨Nat.minFac_prime (by linarith), Nat.minFac_dvd m⟩)
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hle_g, (Nat.le_of_dvd (by linarith) hg_dvd).trans hmH⟩, hg_pr⟩
  rw [Finset.card_eq_sum_card_fiberwise (fun m hm => Finset.mem_coe.mpr (hgpf_in m hm))]
  refine Finset.sum_congr rfl fun g _ => ?_
  have hf_eq : ((Finset.Icc 2 H).filter (fun m => LPFownershipRules.lpfOf m = r)).filter
      (fun m => GPFownershipRules.gpfOf m = g) = jointOwnerShellFinset r g H := by
    ext m; simp only [jointOwnerShellFinset, Finset.mem_filter]
    exact ⟨fun ⟨⟨hm, h1⟩, h2⟩ => ⟨hm, h1, h2⟩, fun ⟨hm, h1, h2⟩ => ⟨⟨hm, h1⟩, h2⟩⟩
  rw [hf_eq]

private theorem partAux_one_pos : ∀ n : ℕ, 1 ≤ partAux n 1
  | 0 => by rw [partAux]
  | n + 1 => by
    rw [partAux, ite_eq_left (Nat.ble_eq.mpr (Nat.zero_le n)), Nat.sub_zero]
    have h := partAux_one_pos n
    linarith

private theorem partAux_mono_right (n : ℕ) : ∀ {k₁ k₂ : ℕ}, k₁ ≤ k₂ → partAux n k₁ ≤ partAux n k₂ := by
  have h0 : ∀ k : ℕ, partAux 0 k = 1 := fun _ => by rw [partAux]
  intro k₁ k₂ hle
  obtain ⟨d, rfl⟩ : ∃ d, k₂ = k₁ + d := ⟨k₂ - k₁, by rw [add_comm, Nat.sub_add_cancel hle]⟩
  clear hle
  induction d with
  | zero => exact le_rfl
  | succ d ih =>
    refine ih.trans ?_
    rcases n with _ | m
    · rw [h0, h0]
    · have hstep : ∀ u v : ℕ, partAux (u + 1) (v + 1) =
          partAux (u + 1) v + (if Nat.ble v u then partAux (u - v) (v + 1) else 0) :=
        fun _ _ => by rw [partAux]
      rw [← add_assoc, hstep m (k₁ + d)]; exact Nat.le_add_right _ _

private theorem one_lt_partExec_iff {b : ℕ} : 1 < partExec b ↔ 2 ≤ b := by
  rcases b with _ | _ | m
  · have hb0 : partExec 0 = 1 := by unfold partExec; rw [partAux]
    rw [hb0]; exact ⟨fun h => by linarith, fun h => by linarith⟩
  · have h1 : partExec 1 = 1 := by
      unfold partExec
      rw [partAux, ite_eq_left (Nat.ble_eq.mpr le_rfl), Nat.sub_zero, partAux, partAux, zero_add]
    rw [h1]; exact ⟨fun h => by linarith, fun h => by linarith⟩
  · refine ⟨fun _ => by linarith, fun _ => ?_⟩
    unfold partExec
    rw [partAux, ite_eq_left (Nat.ble_eq.mpr le_rfl), Nat.sub_self]
    have h0 : partAux 0 (m + 2) = 1 := by rw [partAux]
    have hge1 : 1 ≤ partAux (m + 2) (m + 1) :=
      (partAux_one_pos (m + 2)).trans (partAux_mono_right (m + 2) (by linarith : 1 ≤ m + 1))
    linarith

private theorem one_lt_localHistoryCount_iff {e : ℕ} :
    1 < localHistoryCount e ↔ e = 4 ∨ 6 ≤ e := by
  unfold localHistoryCount; rw [one_lt_partExec_iff]
  rcases lt_or_ge e 6 with hlt6 | hge6
  · interval_cases e <;> norm_num [sqExp, cbExp, Topologies.Domains.NaturalNumbers.natMin]
  · refine ⟨fun _ => Or.inr hge6, fun _ => ?_⟩
    unfold sqExp
    have hcb1 := (ExactSpecies.PrimeEX.PrimeExDefinitions.local_primeEx_reconstruct_and_exclusivity e).2.2.1
    have hdiv3 : 3 ≤ e / 2 := (Nat.le_div_iff_mul_le (by norm_num)).mpr (by linarith)
    have := Nat.sub_add_cancel (hcb1.trans (by linarith : 1 ≤ e / 2)); linarith

/-- **`CR-COM-006`–`007` & `CR-HOR-005`–`006` (Telescoping Surplus Reversal Invariance & Exact Alternate-History Onsets):**
    Includes the exact characterization `r * (p ^ 4) * g < r * (g ^ 4) ↔ p ^ 4 < g ^ 3` (holding at `(2, 3, 5)` and reversing at `(3, 5, 7)`). -/
theorem historySurplus_telescoping_and_altHistory_onsets
    {n H r p g e : ℕ} (hn : 2 ≤ n) :
    (1 < localHistoryCount e ↔ e = 4 ∨ 6 ≤ e) ∧
    (let hs := (LPFownershipRules.lpfSignature n).map (fun pe => localHistoryCount pe.2)
     hs.prod - 1 = historySurplus n ∧ hs.reverse.prod - 1 = historySurplus n) ∧
    (r < g → n ∈ jointOwnerShellFinset r g H → 1 < historyMultiplicity n → r ^ 4 * g ≤ n) ∧
    (Nat.Prime p → r ≤ p → p ≤ g → n ∈ jointOwnerShellFinset r g H →
      1 < localHistoryCount (eDepthExec n p) → altHistoryMinOnset r g p ≤ n) ∧
    (2 ≤ r → r < p → p < g →
      r ^ 4 * g < r * (p ^ 4) * g ∧ r ^ 4 * g < r * (g ^ 4) ∧
      (r * (p ^ 4) * g < r * (g ^ 4) ↔ p ^ 4 < g ^ 3)) := by
  have hn1 : 1 ≤ n := by linarith
  have htel : let hs := (LPFownershipRules.lpfSignature n).map (fun pe => localHistoryCount pe.2)
      hs.prod - 1 = historySurplus n ∧ hs.reverse.prod - 1 = historySurplus n := by
    dsimp only
    have hprod_eq : ((LPFownershipRules.lpfSignature n).map (fun pe => localHistoryCount pe.2)).prod =
        historyMultiplicity n := by
      unfold LPFownershipRules.lpfSignature historyMultiplicity; rw [List.map_map]
      exact list_prod_map_sort_eq_finset_prod (primeSupportFinset n) (fun q => localHistoryCount (eDepthExec n q))
    exact ⟨congrArg (· - 1) hprod_eq, by rw [List.prod_reverse]; exact congrArg (· - 1) hprod_eq⟩
  have honset_all : ∀ q : ℕ, Nat.Prime q → r ≤ q → q ≤ g → n ∈ jointOwnerShellFinset r g H →
      1 < localHistoryCount (eDepthExec n q) → altHistoryMinOnset r g q ≤ n := by
    intro q hq_pr hrq hqg hn_sh hloc
    obtain ⟨_, hr_eq, hg_eq⟩ := Finset.mem_filter.mp hn_sh
    have hr_mem : r ∈ primeSupportFinset n := hr_eq ▸
      (mem_primeSupportFinset_iff hn1).mpr ⟨Nat.minFac_prime (by linarith), Nat.minFac_dvd n⟩
    have hg_mem : g ∈ primeSupportFinset n := hg_eq ▸ GPFownershipRules.gpfOf_mem_primeSupport hn
    obtain ⟨hr_pr, hr_d⟩ := (mem_primeSupportFinset_iff hn1).mp hr_mem
    obtain ⟨hg_pr, hg_d⟩ := (mem_primeSupportFinset_iff hn1).mp hg_mem
    have hvr1 : 1 ≤ eDepthExec n r := by
      obtain ⟨_, hnot⟩ := eDepthExec_spec hn1 hr_pr.two_le
      by_contra h0; rw [Nat.eq_zero_of_not_pos h0, zero_add, pow_one] at hnot; exact hnot hr_d
    have hvg1 : 1 ≤ eDepthExec n g := by
      obtain ⟨_, hnot⟩ := eDepthExec_spec hn1 hg_pr.two_le
      by_contra h0; rw [Nat.eq_zero_of_not_pos h0, zero_add, pow_one] at hnot; exact hnot hg_d
    have hvq4 : 4 ≤ eDepthExec n q := by rcases one_lt_localHistoryCount_iff.mp hloc with h4 | h6 <;> linarith
    have hq_mem : q ∈ primeSupportFinset n := (mem_primeSupportFinset_iff hn1).mpr
      ⟨hq_pr, dvd_trans (dvd_pow_self q (by linarith : eDepthExec n q ≠ 0)) (eDepthExec_spec hn1 hq_pr.two_le).1⟩
    unfold altHistoryMinOnset
    by_cases hrg : r = g
    · subst hrg; obtain rfl : q = r := le_antisymm hqg hrq
      simp only [beq_self_eq_true, ↓reduceIte]
      exact (Nat.pow_le_pow_right hq_pr.pos hvq4).trans (Nat.le_of_dvd hn1 (eDepthExec_spec hn1 hq_pr.two_le).1)
    · rw [beq_eq_false_iff_ne.mpr hrg, ite_eq_right Bool.false_ne_true]
      by_cases hqr : q = r
      · subst hqr; simp only [beq_self_eq_true, ↓reduceIte]
        have hsub : ({q, g} : Finset ℕ) ⊆ primeSupportFinset n := fun x hx =>
          (Finset.mem_insert.mp hx).elim (· ▸ hq_mem) (fun h => (Finset.mem_singleton.mp h) ▸ hg_mem)
        conv_rhs => rw [← CompositeKnowledgeRules.prod_primePower_eq_self hn1]
        exact (Nat.mul_le_mul (Nat.pow_le_pow_right hq_pr.pos hvq4) ((pow_one g).symm.le.trans (Nat.pow_le_pow_right hg_pr.pos hvg1))).trans
          ((Finset.prod_pair hrg).symm.le.trans (Finset.prod_le_prod_of_subset_of_one_le hsub fun x hx _ =>
            Nat.one_le_pow _ _ (((mem_primeSupportFinset_iff hn1).mp hx).1).pos))
      · rw [beq_eq_false_iff_ne.mpr hqr, ite_eq_right Bool.false_ne_true]
        by_cases hqg_b : q = g
        · subst hqg_b; simp only [beq_self_eq_true, ↓reduceIte]
          have hsub : ({r, q} : Finset ℕ) ⊆ primeSupportFinset n := fun x hx =>
            (Finset.mem_insert.mp hx).elim (· ▸ hr_mem) (fun h => (Finset.mem_singleton.mp h) ▸ hq_mem)
          conv_rhs => rw [← CompositeKnowledgeRules.prod_primePower_eq_self hn1]
          exact (Nat.mul_le_mul ((pow_one r).symm.le.trans (Nat.pow_le_pow_right hr_pr.pos hvr1)) (Nat.pow_le_pow_right hq_pr.pos hvq4)).trans
            ((Finset.prod_pair hrg).symm.le.trans (Finset.prod_le_prod_of_subset_of_one_le hsub fun x hx _ =>
              Nat.one_le_pow _ _ (((mem_primeSupportFinset_iff hn1).mp hx).1).pos))
        · rw [beq_eq_false_iff_ne.mpr hqg_b, ite_eq_right Bool.false_ne_true]
          have hsub : ({r, q, g} : Finset ℕ) ⊆ primeSupportFinset n := fun x hx =>
            (Finset.mem_insert.mp hx).elim (· ▸ hr_mem) fun h2 =>
              (Finset.mem_insert.mp h2).elim (· ▸ hq_mem) (fun h => (Finset.mem_singleton.mp h) ▸ hg_mem)
          have hr_not : r ∉ ({q, g} : Finset ℕ) := by simp [Ne.symm hqr, hrg]
          conv_rhs => rw [← CompositeKnowledgeRules.prod_primePower_eq_self hn1]
          calc r * q ^ 4 * g ≤ r ^ eDepthExec n r * (q ^ eDepthExec n q * g ^ eDepthExec n g) := by
                rw [mul_assoc]
                exact Nat.mul_le_mul ((pow_one r).symm.le.trans (Nat.pow_le_pow_right hr_pr.pos hvr1))
                  (Nat.mul_le_mul (Nat.pow_le_pow_right hq_pr.pos hvq4) ((pow_one g).symm.le.trans (Nat.pow_le_pow_right hg_pr.pos hvg1)))
            _ = ∏ x ∈ ({r, q, g} : Finset ℕ), x ^ eDepthExec n x := by rw [Finset.prod_insert hr_not, Finset.prod_pair hqg_b]
            _ ≤ _ := Finset.prod_le_prod_of_subset_of_one_le hsub fun x hx _ =>
                Nat.one_le_pow _ _ (((mem_primeSupportFinset_iff hn1).mp hx).1).pos
  have hcr005 : r < g → n ∈ jointOwnerShellFinset r g H → 1 < historyMultiplicity n → r ^ 4 * g ≤ n := by
    intro hrg hn_sh hgt1
    obtain ⟨_, hr_eq, hg_eq⟩ := Finset.mem_filter.mp hn_sh
    have hex_gt1 : ∃ q ∈ primeSupportFinset n, 1 < localHistoryCount (eDepthExec n q) := by
      by_contra hall_le; push Not at hall_le
      have hprod1 : historyMultiplicity n ≤ 1 := by
        unfold historyMultiplicity
        exact (Finset.prod_le_prod fun q hq => hall_le q hq).trans (by simp)
      linarith
    obtain ⟨q, hq_mem, hq_gt1⟩ := hex_gt1
    obtain ⟨hq_pr, hq_dvd⟩ := (mem_primeSupportFinset_iff hn1).mp hq_mem
    have hr_le_q : r ≤ q := hr_eq ▸ Nat.minFac_le_of_dvd hq_pr.two_le hq_dvd
    have hq_le_g : q ≤ g := hg_eq ▸ GPFownershipRules.mem_primeSupport_le_gpfOf hq_mem
    refine (?_ : r ^ 4 * g ≤ altHistoryMinOnset r g q).trans (honset_all q hq_pr hr_le_q hq_le_g hn_sh hq_gt1)
    have hr_pos : 0 < r := ((Nat.minFac_prime (by linarith : n ≠ 1)).pos).trans_le (le_of_eq hr_eq)
    unfold altHistoryMinOnset; rw [beq_eq_false_iff_ne.mpr hrg.ne, ite_eq_right Bool.false_ne_true]
    by_cases hqr : q = r
    · simp [hqr]
    · rw [beq_eq_false_iff_ne.mpr hqr, ite_eq_right Bool.false_ne_true]
      by_cases hqg : q = g
      · simp only [hqg, beq_self_eq_true, ↓reduceIte]
        calc r ^ 4 * g = r * (r ^ 3 * g) := by ring
          _ ≤ r * (g ^ 3 * g) := Nat.mul_le_mul_left r (Nat.mul_le_mul_right g (Nat.pow_le_pow_left hrg.le 3))
          _ = r * g ^ 4 := by ring
      · rw [beq_eq_false_iff_ne.mpr hqg, ite_eq_right Bool.false_ne_true]
        calc r ^ 4 * g = r * r ^ 3 * g := by ring
          _ ≤ r * r ^ 4 * g := Nat.mul_le_mul_right g (Nat.mul_le_mul_left r (Nat.pow_le_pow_right hr_pos (by norm_num)))
          _ ≤ r * q ^ 4 * g := Nat.mul_le_mul_right g (Nat.mul_le_mul_left r (Nat.pow_le_pow_left hr_le_q 4))
  refine ⟨one_lt_localHistoryCount_iff, htel, hcr005, honset_all p, ?_⟩
  intro hr2 hrp hpg
  have hr_pos : 0 < r := by linarith
  have hg_pos : 0 < g := by linarith
  have hlt1 : r ^ 4 * g < r * (p ^ 4) * g := by
    have hr3_lt_p4 : r ^ 3 < p ^ 4 := lt_of_le_of_lt (Nat.pow_le_pow_right hr_pos (by norm_num : 3 ≤ 4))
      (Nat.pow_lt_pow_left hrp (by norm_num : 4 ≠ 0))
    calc r ^ 4 * g = r * r ^ 3 * g := by ring
      _ < r * p ^ 4 * g := Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hr3_lt_p4 hr_pos) hg_pos
  have hlt2 : r ^ 4 * g < r * (g ^ 4) := by
    have hr3_lt_g3 : r ^ 3 < g ^ 3 := Nat.pow_lt_pow_left (hrp.trans hpg) (by norm_num : 3 ≠ 0)
    calc r ^ 4 * g = r * (r ^ 3 * g) := by ring
      _ < r * (g ^ 3 * g) := Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_right hr3_lt_g3 hg_pos) hr_pos
      _ = r * g ^ 4 := by ring
  have hiff : r * (p ^ 4) * g < r * (g ^ 4) ↔ p ^ 4 < g ^ 3 := by
    have heq_l : r * (p ^ 4) * g = (r * g) * (p ^ 4) := by ring
    have heq_r : r * (g ^ 4) = (r * g) * (g ^ 3) := by ring
    rw [heq_l, heq_r]; exact Nat.mul_lt_mul_left (Nat.mul_pos hr_pos hg_pos)
  exact ⟨hlt1, hlt2, hiff⟩

/-! ### Reusable Signature Composition, Multiset Permutation & Round-Trip Helpers (`CR-COM` / `BC02R` / `BC17`) -/

theorem eDepthExec_pow_prime {p q e : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q) :
    eDepthExec (p ^ e) q = if q = p then e else 0 := by
  induction e with
  | zero =>
    simp only [pow_zero, ite_self]
    obtain ⟨hd, _⟩ := eDepthExec_spec le_rfl hq.two_le
    by_contra hne0; exact hq.not_dvd_one (dvd_trans (dvd_pow_self q hne0) hd)
  | succ m ih =>
    rw [pow_succ', eDepthExec_mul hp.pos (pow_pos hp.pos m) hq, GPFownershipRules.eDepthExec_prime_eq hp hq, ih]
    split_ifs <;> ring

theorem primeSupport_pow_prime {p e : ℕ} (hp : Nat.Prime p) (he : 1 ≤ e) :
    primeSupportFinset (p ^ e) = {p} := by
  ext q; rw [Finset.mem_singleton, mem_primeSupportFinset_iff (pow_pos hp.pos e)]
  exact ⟨fun ⟨hq, hd⟩ => (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hd),
         by rintro rfl; exact ⟨hp, dvd_pow_self q (by linarith)⟩⟩

def posCompositions : ℕ → ℕ → Finset (List ℕ)
  | 0, 0 => {[]}
  | 0, _ + 1 => ∅
  | _ + 1, 0 => ∅
  | 1, t + 1 => {[t + 1]}
  | d + 2, t + 1 =>
    (posCompositions (d + 1) t).image (1 :: ·) ∪
    (posCompositions (d + 2) t).image (fun es => match es with | [] => [] | h :: tl => (h + 1) :: tl)

theorem posCompositions_spec_and_card (m : ℕ) :
    ∀ d : ℕ, 1 ≤ d →
      (∀ es : List ℕ, es ∈ posCompositions d (m + 1) ↔ es.length = d ∧ es.sum = m + 1 ∧ ∀ e ∈ es, 1 ≤ e) ∧
      (posCompositions d (m + 1)).card = Nat.choose m (d - 1) := by
  induction m with
  | zero =>
    intro d hd1
    rcases eq_or_lt_of_le hd1 with rfl | hd_gt1
    · refine ⟨fun es => ?_, by simp [posCompositions]⟩
      simp only [posCompositions, Finset.mem_singleton]
      refine ⟨by rintro rfl; simp, fun ⟨hlen, hsum, _⟩ => ?_⟩
      rcases es with _ | ⟨a, _ | _⟩ <;> simp at hlen hsum; exact congrArg (· :: []) hsum
    · obtain ⟨k, rfl⟩ : ∃ k, d = k + 2 := ⟨d - 2, (Nat.sub_add_cancel (Nat.succ_le_of_lt hd_gt1)).symm⟩
      have hemp : posCompositions (k + 2) 1 = ∅ := by simp [posCompositions]
      refine ⟨fun es => ?_, by rw [hemp]; simp⟩
      rw [hemp]; simp only [Finset.notMem_empty, false_iff]
      rintro ⟨hlen, hsum, hpos⟩
      have hge : es.length ≤ es.sum := by
        clear * - hpos
        induction es with
        | nil => simp
        | cons x xs ih =>
          simp only [List.length_cons, List.sum_cons]
          have := hpos x List.mem_cons_self
          have := ih fun y hy => hpos y (List.mem_cons_of_mem x hy); linarith
      linarith
  | succ m ih =>
    intro d hd1
    rcases eq_or_lt_of_le hd1 with rfl | hd_gt1
    · refine ⟨fun es => ?_, by simp [posCompositions]⟩
      simp only [posCompositions, Finset.mem_singleton]
      refine ⟨by rintro rfl; simp, fun ⟨hlen, hsum, _⟩ => ?_⟩
      rcases es with _ | ⟨a, _ | _⟩ <;> simp at hlen hsum; exact congrArg (· :: []) hsum
    · obtain ⟨k, rfl⟩ : ∃ k, d = k + 2 := ⟨d - 2, (Nat.sub_add_cancel (Nat.succ_le_of_lt hd_gt1)).symm⟩
      obtain ⟨ih1_mem, ih1_card⟩ := ih (k + 1) (by linarith)
      obtain ⟨ih2_mem, ih2_card⟩ := ih (k + 2) (by linarith)
      set incHd : List ℕ → List ℕ := fun es => match es with | [] => [] | h :: tl => (h + 1) :: tl
      have hdisj : Disjoint ((posCompositions (k + 1) (m + 1)).image (1 :: ·))
          ((posCompositions (k + 2) (m + 1)).image incHd) := Finset.disjoint_left.mpr fun xs hx1 hx2 => by
        obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hx1
        obtain ⟨v, hv, heq⟩ := Finset.mem_image.mp hx2
        obtain ⟨hv_len, _, hv_pos⟩ := (ih2_mem v).mp hv
        rcases v with _ | ⟨vh, vtl⟩; · simp at hv_len
        dsimp only [incHd] at heq; have := hv_pos vh List.mem_cons_self
        injection heq with h_hd _; linarith
      have hinj2 : Set.InjOn incHd (↑(posCompositions (k + 2) (m + 1)) : Set (List ℕ)) := fun u hu v hv huv => by
        have hu_len := ((ih2_mem u).mp hu).1; have hv_len := ((ih2_mem v).mp hv).1
        rcases u with _ | ⟨uh, utl⟩; · simp at hu_len
        rcases v with _ | ⟨vh, vtl⟩; · simp at hv_len
        dsimp only [incHd] at huv; injection huv with h1 h2; rw [Nat.succ.inj h1, h2]
      refine ⟨fun es => ?_, ?_⟩
      · unfold posCompositions; simp only [Finset.mem_union, Finset.mem_image]
        constructor
        · rintro (⟨tl, htl, rfl⟩ | ⟨v, hv, rfl⟩)
          · obtain ⟨hl, hs, hp⟩ := (ih1_mem tl).mp htl
            exact ⟨by simp [hl], by simp [hs]; ring, fun e he => (List.mem_cons.mp he).elim (by rintro rfl; exact le_rfl) (hp e)⟩
          · obtain ⟨hl, hs, hp⟩ := (ih2_mem v).mp hv
            rcases v with _ | ⟨vh, vtl⟩; · simp at hl
            dsimp only [incHd]; simp only [List.length_cons, List.sum_cons] at hl hs ⊢
            exact ⟨hl, by linarith, fun e he => (List.mem_cons.mp he).elim
              (by rintro rfl; linarith [hp vh List.mem_cons_self]) (fun hm => hp e (List.mem_cons_of_mem vh hm))⟩
        · rintro ⟨hlen, hsum, hpos⟩
          rcases es with _ | ⟨eh, etl⟩; · simp at hlen
          simp only [List.length_cons, List.sum_cons] at hlen hsum
          rcases eq_or_lt_of_le (hpos eh List.mem_cons_self) with rfl | heh_gt1
          · exact Or.inl ⟨etl, (ih1_mem etl).mpr ⟨Nat.succ.inj hlen, by linarith,
              fun e he => hpos e (List.mem_cons_of_mem 1 he)⟩, rfl⟩
          · have heh_sub : (eh - 1) + 1 = eh := Nat.sub_add_cancel (by linarith)
            refine Or.inr ⟨(eh - 1) :: etl, (ih2_mem _).mpr ⟨by simp [Nat.succ.inj hlen],
              by simp; linarith, fun e he => (List.mem_cons.mp he).elim
                (by rintro rfl; linarith) (fun hm => hpos e (List.mem_cons_of_mem eh hm))⟩, ?_⟩
            dsimp only [incHd]; rw [heh_sub]
      · unfold posCompositions
        rw [Finset.card_union_of_disjoint hdisj,
          Finset.card_image_of_injective _ (fun _ _ h => (List.cons.inj h).2),
          Finset.card_image_of_injOn hinj2, ih1_card, ih2_card]
        simpa using (Nat.choose_succ_succ m k).symm

noncomputable def permFinsetAux : ℕ → Multiset ℕ → Finset (List ℕ)
  | 0, _ => {[]}
  | d + 1, M => M.toFinset.biUnion fun a => (permFinsetAux d (M.erase a)).image (a :: ·)

private theorem sum_toFinset_count (M : Multiset ℕ) :
    (∑ x ∈ M.toFinset, M.count x) = M.card := by
  induction M using Multiset.induction_on with
  | empty => simp
  | @cons a s ih =>
    rw [Multiset.toFinset_cons]
    by_cases ha : a ∈ s.toFinset
    · rw [Finset.insert_eq_of_mem ha, ← Finset.add_sum_erase _ _ ha, Multiset.count_cons_self]
      have hcongr : ∑ x ∈ s.toFinset.erase a, (a ::ₘ s).count x = ∑ x ∈ s.toFinset.erase a, s.count x :=
        Finset.sum_congr rfl fun x hx => Multiset.count_cons_of_ne (Finset.mem_erase.mp hx).1 s
      rw [hcongr, show (a ::ₘ s).card = s.card + 1 from Multiset.card_cons a s, ← ih,
        ← Finset.add_sum_erase _ _ ha]; ring
    · rw [Finset.sum_insert ha, Multiset.count_cons_self,
        Multiset.count_eq_zero_of_notMem (Multiset.mem_toFinset.not.mp ha), zero_add]
      have hcongr : ∑ x ∈ s.toFinset, (a ::ₘ s).count x = ∑ x ∈ s.toFinset, s.count x :=
        Finset.sum_congr rfl fun x hx => Multiset.count_cons_of_ne (fun h => ha (by rw [← h]; exact hx)) s
      rw [hcongr, ih, Multiset.card_cons, add_comm]

theorem permFinsetAux_spec_and_card :
    ∀ (d : ℕ) (M : Multiset ℕ), M.card = d →
      (∀ es : List ℕ, es ∈ permFinsetAux d M ↔ Multiset.ofList es = M) ∧
      (permFinsetAux d M).card * (∏ x ∈ M.toFinset, (M.count x).factorial) = d.factorial := by
  intro d; induction d with
  | zero =>
    intro M hcard; obtain rfl : M = 0 := Multiset.card_eq_zero.mp hcard
    exact ⟨fun es => by simp [permFinsetAux, Multiset.coe_eq_zero], by simp [permFinsetAux]⟩
  | succ d ih =>
    intro M hcard
    have hdisj : (M.toFinset : Set ℕ).PairwiseDisjoint fun a => (permFinsetAux d (M.erase a)).image (a :: ·) :=
      fun a _ b _ hab => Finset.disjoint_left.mpr fun xs hxa hxb => by
        obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hxa
        obtain ⟨_, _, heq⟩ := Finset.mem_image.mp hxb
        exact hab (List.cons.inj heq).1.symm
    have hera_card : ∀ a ∈ M.toFinset, (M.erase a).card = d := fun a ha => by
      rw [Multiset.card_erase_of_mem (Multiset.mem_toFinset.mp ha), hcard]; rfl
    refine ⟨fun es => ?_, ?_⟩
    · unfold permFinsetAux; simp only [Finset.mem_biUnion, Multiset.mem_toFinset, Finset.mem_image]
      constructor
      · rintro ⟨a, haM, tl, htl, rfl⟩
        change a ::ₘ Multiset.ofList tl = M
        rw [((ih (M.erase a) (hera_card a (Multiset.mem_toFinset.mpr haM))).1 tl).mp htl,
          Multiset.cons_erase haM]
      · intro hes; rcases es with _ | ⟨a, tl⟩
        · rw [Multiset.coe_nil] at hes; subst hes; simp at hcard
        · have hes' : a ::ₘ Multiset.ofList tl = M := hes
          have haM : a ∈ M := hes' ▸ Multiset.mem_cons_self a (Multiset.ofList tl)
          have htl_eq : Multiset.ofList tl = M.erase a := by
            rw [← hes', Multiset.erase_cons_head]
          exact ⟨a, haM, tl, ((ih (M.erase a) (hera_card a (Multiset.mem_toFinset.mpr haM))).1 tl).mpr htl_eq, rfl⟩
    · unfold permFinsetAux; rw [Finset.card_biUnion hdisj]
      set P_M := ∏ x ∈ M.toFinset, (M.count x).factorial
      rw [Finset.sum_mul]
      have hterm : ∀ a ∈ M.toFinset,
          ((permFinsetAux d (M.erase a)).image (a :: ·)).card * P_M = M.count a * d.factorial := by
        intro a ha
        have haM : a ∈ M := Multiset.mem_toFinset.mp ha
        have hca_pos : 1 ≤ M.count a := Multiset.count_pos.mpr haM
        rw [Finset.card_image_of_injective _ (fun _ _ h => (List.cons.inj h).2)]
        have hP_split : P_M = M.count a * ∏ x ∈ (M.erase a).toFinset, ((M.erase a).count x).factorial := by
          have hfac : (M.count a).factorial = M.count a * (M.count a - 1).factorial :=
            (Nat.mul_factorial_pred (by linarith)).symm
          have hsub_tf : (M.erase a).toFinset ⊆ M.toFinset := fun x hx =>
            Multiset.mem_toFinset.mpr (Multiset.mem_of_mem_erase (Multiset.mem_toFinset.mp hx))
          have hprod_era : (∏ x ∈ (M.erase a).toFinset, ((M.erase a).count x).factorial) =
              ∏ x ∈ M.toFinset, ((M.erase a).count x).factorial :=
            Finset.prod_subset hsub_tf fun x _ hx_not => by
              rw [Multiset.count_eq_zero.mpr (Multiset.mem_toFinset.not.mp hx_not), Nat.factorial_zero]
          have hera_rest : ∀ x ∈ M.toFinset.erase a, ((M.erase a).count x).factorial = (M.count x).factorial :=
            fun x hx => by rw [Multiset.count_erase_of_ne (Finset.mem_erase.mp hx).1]
          rw [hprod_era, ← Finset.mul_prod_erase M.toFinset _ ha, Multiset.count_erase_self,
            Finset.prod_congr rfl hera_rest]; dsimp only [P_M]
          rw [← Finset.mul_prod_erase M.toFinset _ ha, hfac, mul_assoc]
        rw [hP_split, ← mul_assoc, mul_comm _ (M.count a), mul_assoc, (ih (M.erase a) (hera_card a ha)).2]
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, sum_toFinset_count, hcard, Nat.factorial_succ]

def evalPrimeSig (S_sub : Finset ℕ) (es : List ℕ) : ℕ :=
  ((S_sub.sort (· ≤ ·)).zipWith (fun p e => p ^ e) es).prod

private theorem evalPrimeSig_list_props :
    ∀ (ps es : List ℕ), ps.Nodup → (∀ p ∈ ps, Nat.Prime p) →
      es.length = ps.length → (∀ e ∈ es, 1 ≤ e) →
      let n := (ps.zipWith (fun p e => p ^ e) es).prod
      1 ≤ n ∧ primeSupportFinset n = ps.toFinset ∧
      ((ps.map (fun p => (p, eDepthExec n p))).map Prod.snd = es) := by
  intro ps; induction ps with
  | nil =>
    intro es _ _ hlen _; obtain rfl : es = [] := List.length_eq_zero_iff.mp hlen
    refine ⟨le_rfl, ?_, rfl⟩
    ext q; simp only [List.zipWith_nil_left, List.prod_nil, List.toFinset_nil, Finset.notMem_empty, iff_false]
    rw [mem_primeSupportFinset_iff le_rfl]; exact fun ⟨hq, hd⟩ => hq.not_dvd_one hd
  | cons p ps ih =>
    intro es hnd hpr hlen hpos
    rcases es with _ | ⟨e, es⟩; · simp at hlen
    simp only [List.length_cons, Nat.succ.injEq] at hlen
    obtain ⟨hp_notin, hnd_tl⟩ := List.nodup_cons.mp hnd
    have hp_pr : Nat.Prime p := hpr p List.mem_cons_self
    have hpr_tl : ∀ q ∈ ps, Nat.Prime q := fun q hq => hpr q (List.mem_cons_of_mem p hq)
    have he1 : 1 ≤ e := hpos e List.mem_cons_self
    obtain ⟨hm1, hsupp_m, hmap_m⟩ := ih es hnd_tl hpr_tl hlen (fun x hx => hpos x (List.mem_cons_of_mem e hx))
    set m := (ps.zipWith (fun q x => q ^ x) es).prod
    have hpe1 : 1 ≤ p ^ e := pow_pos hp_pr.pos e
    have hn1 : 1 ≤ p ^ e * m := Nat.mul_pos hpe1 hm1
    have hp_not_ps : p ∉ ps.toFinset := fun hm => hp_notin (List.mem_toFinset.mp hm)
    have hsupp_n : primeSupportFinset (p ^ e * m) = (p :: ps).toFinset := by
      ext q; rw [List.toFinset_cons, Finset.mem_insert, mem_primeSupportFinset_iff hn1]
      constructor
      · rintro ⟨hq, hd⟩; rcases hq.dvd_mul.mp hd with hdp | hdm
        · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq hp_pr).mp (hq.dvd_of_dvd_pow hdp))
        · exact Or.inr (hsupp_m ▸ (mem_primeSupportFinset_iff hm1).mpr ⟨hq, hdm⟩)
      · rintro (rfl | hqm)
        · exact ⟨hp_pr, dvd_mul_of_dvd_left (dvd_pow_self q (by linarith)) m⟩
        · obtain ⟨hq, hdm⟩ := (mem_primeSupportFinset_iff hm1).mp (hsupp_m.symm ▸ hqm)
          exact ⟨hq, dvd_mul_of_dvd_right hdm (p ^ e)⟩
    have hv_p : eDepthExec (p ^ e * m) p = e := by
      rw [eDepthExec_mul hpe1 hm1 hp_pr, eDepthExec_pow_prime hp_pr hp_pr, ite_eq_left rfl]
      have h0 : eDepthExec m p = 0 := by
        obtain ⟨hdm, _⟩ := eDepthExec_spec hm1 hp_pr.two_le
        by_contra hne0
        exact hp_not_ps (hsupp_m ▸ (mem_primeSupportFinset_iff hm1).mpr ⟨hp_pr, dvd_trans (dvd_pow_self p hne0) hdm⟩)
      rw [h0, add_zero]
    have hv_tl : ∀ q ∈ ps, eDepthExec (p ^ e * m) q = eDepthExec m q := fun q hq => by
      have hq_pr := hpr_tl q hq
      have hqp_ne : q ≠ p := fun heq => hp_notin (heq ▸ hq)
      rw [eDepthExec_mul hpe1 hm1 hq_pr, eDepthExec_pow_prime hp_pr hq_pr, ite_eq_right hqp_ne, zero_add]
    refine ⟨hn1, hsupp_n, ?_⟩
    rw [List.map_cons, List.map_cons, List.cons.injEq]
    refine ⟨hv_p, ?_⟩
    rw [List.map_map] at hmap_m ⊢
    exact (List.map_congr_left (fun q hq => hv_tl q hq)).trans hmap_m

theorem evalPrimeSig_roundtrip {S_sub : Finset ℕ} {es : List ℕ}
    (hne : S_sub.Nonempty) (hpr : ∀ p ∈ S_sub, Nat.Prime p)
    (hlen : es.length = S_sub.card) (hpos : ∀ e ∈ es, 1 ≤ e) :
    let n := evalPrimeSig S_sub es
    2 ≤ n ∧ primeSupportFinset n = S_sub ∧
    (LPFownershipRules.lpfSignature n).map Prod.snd = es ∧
    smallOmega n = S_sub.card ∧ bigOmega n = es.sum := by
  set ps := S_sub.sort (· ≤ ·)
  have hps_tf : ps.toFinset = S_sub := by ext x; rw [List.mem_toFinset, Finset.mem_sort]
  have hps_nd : ps.Nodup :=
    Multiset.coe_nodup.mp ((Finset.sort_eq S_sub (· ≤ ·)).symm ▸ S_sub.nodup)
  obtain ⟨hn1, hsupp, hmap⟩ := evalPrimeSig_list_props ps es hps_nd
    (fun p hp => hpr p ((Finset.mem_sort (· ≤ ·)).mp hp)) (hlen.trans (Finset.length_sort (· ≤ ·)).symm) hpos
  set n := evalPrimeSig S_sub es
  have hsupp_eq : primeSupportFinset n = S_sub := hsupp.trans hps_tf
  obtain ⟨q0, hq0⟩ := hne
  have hn2 : 2 ≤ n := by
    by_contra hlt2
    have hn_eq1 : n = 1 := le_antisymm (by linarith) hn1
    have hq0_one : q0 ∈ primeSupportFinset 1 := by rw [← hn_eq1, hsupp_eq]; exact hq0
    exact ((mem_primeSupportFinset_iff le_rfl).mp hq0_one).1.not_dvd_one
      ((mem_primeSupportFinset_iff le_rfl).mp hq0_one).2
  have hsig_snd : (LPFownershipRules.lpfSignature n).map Prod.snd = es := by
    unfold LPFownershipRules.lpfSignature; rw [hsupp_eq]; exact hmap
  have hbig : bigOmega n = es.sum := by
    rw [← hsig_snd]; unfold LPFownershipRules.lpfSignature; rw [List.map_map]
    have hperm : Multiset.ofList ((primeSupportFinset n).sort (· ≤ ·)) = (primeSupportFinset n).val :=
      Finset.sort_eq (primeSupportFinset n) (· ≤ ·)
    calc bigOmega n = ((primeSupportFinset n).val.map (fun p => eDepthExec n p)).sum := rfl
      _ = ((Multiset.ofList ((primeSupportFinset n).sort (· ≤ ·))).map (fun p => eDepthExec n p)).sum := by rw [hperm]
      _ = _ := rfl
  exact ⟨hn2, hsupp_eq, hsig_snd, (smallOmega_eq_card n).trans (congrArg Finset.card hsupp_eq), hbig⟩

theorem evalPrimeSig_of_n {n : ℕ} (hn2 : 2 ≤ n) :
    evalPrimeSig (primeSupportFinset n) ((LPFownershipRules.lpfSignature n).map Prod.snd) = n ∧
    ((LPFownershipRules.lpfSignature n).map Prod.snd).length = smallOmega n ∧
    ((LPFownershipRules.lpfSignature n).map Prod.snd).sum = bigOmega n ∧
    ∀ e ∈ (LPFownershipRules.lpfSignature n).map Prod.snd, 1 ≤ e := by
  have hn1 : 1 ≤ n := by linarith
  set S := primeSupportFinset n; set ps := S.sort (· ≤ ·)
  have hzip : ps.zipWith (fun p e => p ^ e) (ps.map (fun p => eDepthExec n p)) =
      ps.map (fun p => p ^ eDepthExec n p) := by
    clear * -; induction ps with | nil => rfl | cons x xs ih => simp [ih]
  have heval : evalPrimeSig S ((LPFownershipRules.lpfSignature n).map Prod.snd) = n := by
    unfold evalPrimeSig LPFownershipRules.lpfSignature; rw [List.map_map]
    change (ps.zipWith (fun p e => p ^ e) (ps.map (fun p => eDepthExec n p))).prod = n
    rw [hzip, list_prod_map_sort_eq_finset_prod]
    exact CompositeKnowledgeRules.prod_primePower_eq_self hn1
  have hlen : ((LPFownershipRules.lpfSignature n).map Prod.snd).length = smallOmega n := by
    unfold LPFownershipRules.lpfSignature; rw [smallOmega_eq_card]; simp [Finset.length_sort]
  have hsum : ((LPFownershipRules.lpfSignature n).map Prod.snd).sum = bigOmega n := by
    unfold LPFownershipRules.lpfSignature; rw [List.map_map]
    have hperm : Multiset.ofList ps = S.val := Finset.sort_eq S (· ≤ ·)
    calc (ps.map (fun p => eDepthExec n p)).sum
        = ((Multiset.ofList ps).map (fun p => eDepthExec n p)).sum := rfl
      _ = (S.val.map (fun p => eDepthExec n p)).sum := by rw [hperm]
      _ = _ := rfl
  refine ⟨heval, hlen, hsum, fun e he => ?_⟩
  unfold LPFownershipRules.lpfSignature at he; rw [List.map_map, List.mem_map] at he
  obtain ⟨p, hp_ps, rfl⟩ := he
  dsimp only [Function.comp]
  obtain ⟨hp_pr, hp_dvd⟩ := (mem_primeSupportFinset_iff hn1).mp ((Finset.mem_sort (· ≤ ·)).mp hp_ps)
  obtain ⟨_, hnot⟩ := eDepthExec_spec hn1 hp_pr.two_le
  by_contra h0; rw [Nat.eq_zero_of_not_pos h0, zero_add, pow_one] at hnot; exact hnot hp_dvd

theorem sqCubeSameAndDistinctCounts_sum_eq_prod (n : ℕ) :
    let p := sqCubeSameAndDistinctCounts n
    let A_cnt := ((ExactSpecies.PrimeEX.DehydratingPrimeEx.primeSupportFinset n).filter
      (fun q => 1 ≤ ExactSpecies.PrimeEX.PrimeExDefinitions.sqExp
        (Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n q))).card
    let C_cnt := (ExactSpecies.RSC_canonicalDefinitions.indexedRSC5Of n).ell
    p.1 = (ExactSpecies.RSC_canonicalDefinitions.indexedRSC5Of n).s ∧
    p.1 + p.2 = A_cnt * C_cnt := by
  dsimp only [sqCubeSameAndDistinctCounts]
  refine ⟨rfl, ?_⟩
  set S := primeSupportFinset n
  set s_val := (indexedRSC5Of n).s
  set A_cnt := (S.filter (fun q => 1 ≤ sqExp (eDepthExec n q))).card
  set C_cnt := (indexedRSC5Of n).ell
  have hs_le_A : s_val ≤ A_cnt := by
    dsimp only [A_cnt, s_val, indexedRSC5Of]; rw [Finset.card_filter]
    refine Finset.sum_le_sum fun q _ => ?_
    have hcb_le1 := (ExactSpecies.PrimeEX.PrimeExDefinitions.local_primeEx_reconstruct_and_exclusivity
      (eDepthExec n q)).2.2.1
    unfold ExactSpecies.PrimeEX.PrimeExDefinitions.sharedInd ExactSpecies.PrimeEX.PrimeExDefinitions.sqInd
      Topologies.Domains.NaturalNumbers.natMin
    rcases le_or_gt 1 (sqExp (eDepthExec n q)) with h1 | h0
    · rw [ite_eq_left h1, Nat.sub_eq_zero_of_le h1, Nat.sub_zero, one_mul]; exact hcb_le1
    · have hz : sqExp (eDepthExec n q) = 0 := by linarith
      rw [ite_eq_right (not_le_of_gt h0), hz, Nat.sub_zero, Nat.sub_self, zero_mul]
  have hs_le_C : s_val ≤ C_cnt := by
    dsimp only [s_val, C_cnt, indexedRSC5Of]
    refine Finset.sum_le_sum fun q _ => ?_
    unfold ExactSpecies.PrimeEX.PrimeExDefinitions.sharedInd ExactSpecies.PrimeEX.PrimeExDefinitions.sqInd
      Topologies.Domains.NaturalNumbers.natMin
    calc (1 - (1 - sqExp (eDepthExec n q))) * cbExp (eDepthExec n q)
        ≤ 1 * cbExp (eDepthExec n q) := Nat.mul_le_mul_right _ (Nat.sub_le 1 _)
      _ = cbExp (eDepthExec n q) := one_mul _
  have hs_le_prod : s_val ≤ A_cnt * C_cnt := by
    rcases eq_or_lt_of_le (Nat.zero_le C_cnt) with hC0 | hC_pos
    · have hs0 : s_val = 0 := le_antisymm (hs_le_C.trans hC0.symm.le) (Nat.zero_le _)
      rw [hs0]; exact Nat.zero_le _
    · calc s_val ≤ A_cnt * 1 := by rw [mul_one]; exact hs_le_A
        _ ≤ A_cnt * C_cnt := Nat.mul_le_mul_left A_cnt (Nat.succ_le_of_lt hC_pos)
  exact Nat.add_sub_of_le hs_le_prod

end

end ExactFlickerTheorem.LimitsAndBounds.PseudoGPFownershipRules
