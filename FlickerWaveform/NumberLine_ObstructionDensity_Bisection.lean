module

public import FlickerWaveform.WaveSegmentDefinition
public import FlickerWaveform.SquariorialCuborial_Anchor_Lighthouse
public import ExactSpecies.ExactSpecies_canonicalDefinitions
public import ExactSpecies.PseudoExactSpeciesDefinitions

set_option autoImplicit false

namespace ExactFlickerTheorem.FlickerWaveform.NumberLine_ObstructionDensity_Bisection

@[expose] public section

/-- **Pure Symbolic Stage-Selector Primorial Tower (`GUARD-01`, `GUARD-39`, `GUARD-42`, `ResearchConvoBisections.pdf` p. 73):** -/
def stagePrimeList : ℕ → List ℕ
  | 0 => []
  | 1 => [2]
  | k + 2 =>
    let prev := stagePrimeList (k + 1)
    let W := prev.prod
    let U_nonunit := (Topologies.ModularTopologies.unitResidueFinset W).erase 1
    let p_next := if h : U_nonunit.Nonempty then U_nonunit.min' h else W + 1
    prev ++ [p_next]

def stagePrimorial (s : ℕ) : ℕ := (stagePrimeList s).prod
def stageMaxPrime  (s : ℕ) : ℕ := (stagePrimeList s).getLastD 1
def stageNextPrime (s : ℕ) : ℕ := stageMaxPrime (s + 1)

/-- **Progressive Rescued Stage-`s` Coset Predicate (`Step253a.inStageCoset`, `ResearchConvoBisections.pdf` pp. 46, 73):** -/
def inStageCoset (s n : ℕ) : Prop :=
  (n ≤ stageMaxPrime s ∧ Nat.Prime n) ∨
  (stageMaxPrime s < n ∧ Nat.Coprime n (stagePrimorial s))

/-- Bisects any finite number-line window `I : Finset ℕ` by a Lighthouse modulus `W_s`: -/
def wheelEliminatedSlice (W_s : ℕ) (I : Finset ℕ) : Finset ℕ := I.filter (fun n => ¬ Nat.Coprime n W_s)
def roughCosetSlice (W_s : ℕ) (I : Finset ℕ) : Finset ℕ := I.filter (fun n => Nat.Coprime n W_s)

/-- **1D Single-Rail vs. 2D Worst-Case Bilateral Odd-MUR Wheel Survival Fractions (`ResearchConvoBisections.pdf` pp. 31–32):** -/
def singleRailWheelSurvivalQ (s : ℕ) : ℚ :=
  ∏ p ∈ (stagePrimeList s).toFinset, (((p - 1 : ℕ) : ℚ) / (p : ℚ))
def bilateralOddMURSurvivalQ (s : ℕ) : ℚ :=
  ∏ p ∈ ((stagePrimeList s).toFinset).erase 2, (((p - 2 : ℕ) : ℚ) / (p : ℚ))

/-- **4-Chain Pseudoprime Predicates Separating Pure Cubes from Shared Powers (`Step253b` / Artifact 1 Fix):** -/
def isPseudoSquare (n : ℕ) : Prop :=
  2 ≤ n ∧ (let I := ExactSpecies.RSC_canonicalDefinitions.indexedRSC5Of n; I.k = 0 ∧ I.ell = 0 ∧ 1 ≤ I.j0)
def isPureCubeTower (n : ℕ) : Prop :=
  2 ≤ n ∧ (let I := ExactSpecies.RSC_canonicalDefinitions.indexedRSC5Of n; I.k = 0 ∧ I.j0 = 0 ∧ 1 ≤ I.ell ∧ I.s = 0)
def isSharedCubePower (n : ℕ) : Prop :=
  2 ≤ n ∧ (let I := ExactSpecies.RSC_canonicalDefinitions.indexedRSC5Of n; I.k = 0 ∧ I.j0 = 0 ∧ 1 ≤ I.ell ∧ 1 ≤ I.s)

/-- **Square-Horizon Caterpillar Gait Slot Budget (`ResearchConvoBisections.pdf` pp. 47–48, 74):** -/
def maxSafeOddSlots (x_lo : ℕ) : ℕ := (x_lo * x_lo - x_lo) / 2

theorem bisection_disjoint_partition (W_s : ℕ) (I : Finset ℕ) :
    Disjoint (wheelEliminatedSlice W_s I) (roughCosetSlice W_s I) ∧
    wheelEliminatedSlice W_s I ∪ roughCosetSlice W_s I = I ∧
    (wheelEliminatedSlice W_s I).card + (roughCosetSlice W_s I).card = I.card := by
  unfold wheelEliminatedSlice roughCosetSlice
  have hdisj : Disjoint (I.filter fun n => ¬ Nat.Coprime n W_s)
      (I.filter fun n => Nat.Coprime n W_s) :=
    Finset.disjoint_filter.mpr fun _ _ hnot hyes => hnot hyes
  have huni :
      (I.filter fun n => ¬ Nat.Coprime n W_s) ∪ (I.filter fun n => Nat.Coprime n W_s) = I := by
    rw [Finset.union_comm]
    exact Finset.filter_union_filter_not_eq (fun n => Nat.Coprime n W_s) I
  exact ⟨hdisj, huni, by rw [← Finset.card_union_of_disjoint hdisj, huni]⟩

private theorem getLastD_append_singleton : ∀ (xs : List ℕ) (a d : ℕ),
    (xs ++ [a]).getLastD d = a
  | [], _, _ => rfl
  | [_], _, _ => rfl
  | _ :: y :: ys, a, d => getLastD_append_singleton (y :: ys) a d

private theorem prime_dvd_list_prod_iff {L : List ℕ} {q : ℕ}
    (hq : Nat.Prime q) (hL : ∀ p ∈ L, Nat.Prime p) :
    q ∣ L.prod ↔ q ∈ L := by
  induction L with
  | nil => simp [hq.not_dvd_one]
  | cons a tl ih =>
    rw [List.prod_cons, hq.dvd_mul, List.mem_cons,
      ih (fun p hp => hL p (List.mem_cons_of_mem a hp)),
      Nat.prime_dvd_prime_iff_eq hq (hL a List.mem_cons_self)]

private theorem stagePrimeList_two_eq : stagePrimeList 2 = [2, 3] := rfl

private theorem stagePrimeList_inv : ∀ s : ℕ, 1 ≤ s →
    (stagePrimeList s).Nodup ∧
    2 ∈ stagePrimeList s ∧
    (2 ≤ s → 3 ∈ stagePrimeList s) ∧
    (∀ p ∈ stagePrimeList s, Nat.Prime p ∧ p ≤ stageMaxPrime s) ∧
    (∀ q : ℕ, Nat.Prime q → q ≤ stageMaxPrime s → q ∈ stagePrimeList s) ∧
    Nat.Prime (stageMaxPrime s) := by
  intro s hs1
  obtain ⟨d, rfl⟩ : ∃ d, s = d + 1 := ⟨s - 1, (Nat.sub_add_cancel hs1).symm⟩
  induction d with
  | zero =>
    refine ⟨by simp [stagePrimeList], by simp [stagePrimeList], fun h => by linarith, ?_, ?_, Nat.prime_two⟩
    · intro p hp; simp only [stagePrimeList, List.mem_singleton] at hp; subst hp; exact ⟨Nat.prime_two, le_rfl⟩
    · intro q hq hle; obtain rfl : q = 2 := le_antisymm hle hq.two_le; simp [stagePrimeList]
  | succ m ih =>
    rcases m with _ | k
    · rw [stagePrimeList_two_eq, show stageMaxPrime 2 = 3 from rfl]
      refine ⟨by simp, by simp, fun _ => by simp, ?_, ?_, by norm_num⟩
      · intro p hp; rcases List.mem_cons.mp hp with rfl | hp_tl
        · exact ⟨Nat.prime_two, by norm_num⟩
        · exact (List.mem_cons.mp hp_tl).elim (fun h => by subst h; exact ⟨by norm_num, le_rfl⟩) (fun h => nomatch h)
      · intro q hq hq3; simp only [List.mem_cons, List.not_mem_nil, or_false]
        exact (eq_or_lt_of_le hq.two_le).elim (fun h => Or.inl h.symm)
          (fun hgt2 => Or.inr (le_antisymm hq3 (Nat.succ_le_of_lt hgt2)))
    · obtain ⟨hnodup, h2_in, h3_in_imp, hmem_spec, hall_le, _⟩ := ih (Nat.succ_pos (k + 1))
      have h3_in : 3 ∈ stagePrimeList (k + 2) := h3_in_imp (by linarith)
      set prev := stagePrimeList (k + 2); set W := prev.prod
      set U_nonunit := (Topologies.ModularTopologies.unitResidueFinset W).erase 1
      have hW_ge6 : 6 ≤ W := by
        have hsub : ({2, 3} : Finset ℕ) ⊆ prev.toFinset := fun x hx => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rw [List.mem_toFinset]
          rcases hx with rfl | rfl <;> assumption
        have hprod_fin : ∏ p ∈ prev.toFinset, p = W := by simpa using List.prod_toFinset (f := id) hnodup
        calc 6 = ∏ p ∈ ({2, 3} : Finset ℕ), p := by norm_num
          _ ≤ ∏ p ∈ prev.toFinset, p := Finset.prod_le_prod_of_subset_of_one_le hsub
                (fun p hp _ => (hmem_spec p (List.mem_toFinset.mp hp)).1.pos)
          _ = W := hprod_fin
      have hW_sub : (W - 1) + 1 = W := Nat.sub_add_cancel (by linarith)
      have hU_ne : U_nonunit.Nonempty := by
        let r := (W - 1).minFac
        have hr_pr : Nat.Prime r := Nat.minFac_prime (by linarith)
        have hr_ltW : r < W :=
          lt_of_le_of_lt (Nat.minFac_le (by linarith)) (by linarith)
        have hr_cop : Nat.Coprime r W := by
          apply Nat.coprime_of_dvd'
          intro c _ hcr hcW
          have hc_sub : c ∣ W - 1 := dvd_trans hcr (Nat.minFac_dvd (W - 1))
          rw [← hW_sub] at hcW
          exact (Nat.dvd_add_right hc_sub).mp hcW
        refine ⟨r, Finset.mem_erase.mpr ⟨by linarith [hr_pr.two_le], ?_⟩⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hr_ltW, hr_cop⟩
      set p_next := U_nonunit.min' hU_ne
      have hstep_list : stagePrimeList (k + 3) = prev ++ [p_next] := by
        show prev ++ [if h : U_nonunit.Nonempty then U_nonunit.min' h else W + 1] = prev ++ [p_next]
        split_ifs; rfl
      have hstep_max : stageMaxPrime (k + 3) = p_next := by
        unfold stageMaxPrime; rw [hstep_list, getLastD_append_singleton]
      have hp_mem : p_next ∈ U_nonunit := Finset.min'_mem U_nonunit hU_ne
      obtain ⟨hp_ne1, hp_unit⟩ := Finset.mem_erase.mp hp_mem
      obtain ⟨hp_ltW_mem, hp_copW⟩ := Finset.mem_filter.mp hp_unit
      have hp_ltW : p_next < W := Finset.mem_range.mp hp_ltW_mem
      have hp_ge2 : 2 ≤ p_next := by
        rcases hp_eq : p_next with _ | _ | u
        · rw [hp_eq] at hp_copW
          have : W = 1 := (Nat.coprime_zero_left W).mp hp_copW; linarith
        · exact absurd hp_eq hp_ne1
        · linarith
      have hp_pr : Nat.Prime p_next := by
        by_contra hnp
        let d := p_next.minFac
        have hd_pr : Nat.Prime d := Nat.minFac_prime (by linarith)
        have hd_sq : d * d ≤ p_next := by
          simpa [sq] using Nat.minFac_sq_le_self (by linarith : 0 < p_next) hnp
        have hd_lt : d < p_next := by nlinarith [hd_pr.two_le]
        have hd_copW : Nat.Coprime d W :=
          Nat.coprime_of_dvd' fun c _ hcd hcW =>
            hp_copW.gcd_eq_one ▸ Nat.dvd_gcd (dvd_trans hcd (Nat.minFac_dvd p_next)) hcW
        have hd_in_U : d ∈ U_nonunit := Finset.mem_erase.mpr ⟨by linarith [hd_pr.two_le],
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (lt_trans hd_lt hp_ltW), hd_copW⟩⟩
        exact not_le_of_gt hd_lt (Finset.min'_le U_nonunit d hd_in_U)
      have hp_not_prev : p_next ∉ prev := fun hin =>
        hp_pr.not_dvd_one (hp_copW.gcd_eq_one ▸ Nat.dvd_gcd (dvd_refl p_next) (List.dvd_prod hin))
      have hmax_lt_p : stageMaxPrime (k + 2) < p_next := by
        by_contra hle; exact hp_not_prev (hall_le p_next hp_pr (Nat.le_of_not_gt hle))
      rw [hstep_list, hstep_max]
      refine ⟨List.nodup_append.mpr ⟨hnodup, List.nodup_singleton p_next, ?_⟩,
        List.mem_append_left _ h2_in, fun _ => List.mem_append_left _ h3_in, ?_, ?_, hp_pr⟩
      · intro x hx y hy heq
        rw [List.mem_singleton.mp hy] at heq; exact hp_not_prev (heq ▸ hx)
      · intro p hp_in
        rcases List.mem_append.mp hp_in with hp_prev | hp_sing
        · exact ⟨(hmem_spec p hp_prev).1, le_of_lt (lt_of_le_of_lt (hmem_spec p hp_prev).2 hmax_lt_p)⟩
        · rw [List.mem_singleton.mp hp_sing]; exact ⟨hp_pr, le_rfl⟩
      · intro q hq hq_le
        rcases le_or_gt q (stageMaxPrime (k + 2)) with hle_old | hgt_old
        · exact List.mem_append_left _ (hall_le q hq hle_old)
        · apply List.mem_append_right; rw [List.mem_singleton]
          have hq_not_dvdW : ¬ (q ∣ W) := fun hdvd =>
            not_lt_of_ge
              (hmem_spec q ((prime_dvd_list_prod_iff hq (fun p hp => (hmem_spec p hp).1)).mp hdvd)).2
              hgt_old
          have hq_in_U : q ∈ U_nonunit := Finset.mem_erase.mpr ⟨by linarith [hq.two_le],
            Finset.mem_filter.mpr
              ⟨Finset.mem_range.mpr (lt_of_le_of_lt hq_le hp_ltW), hq.coprime_iff_not_dvd.mpr hq_not_dvdW⟩⟩
          exact le_antisymm hq_le (Finset.min'_le U_nonunit q hq_in_U)

private theorem stagePrimeList_succ_append {s : ℕ} (hs1 : 1 ≤ s) :
    stagePrimeList (s + 1) = stagePrimeList s ++ [stageNextPrime s] ∧
    stageMaxPrime s < stageNextPrime s := by
  obtain ⟨_, _, _, _, hall_s, _⟩ := stagePrimeList_inv s hs1
  obtain ⟨hnod_s1, _, _, _, _, hpr_next⟩ := stagePrimeList_inv (s + 1) (by linarith)
  obtain ⟨k, rfl⟩ : ∃ k, s = k + 1 := ⟨s - 1, (Nat.sub_add_cancel hs1).symm⟩
  have happ : stagePrimeList (k + 2) = stagePrimeList (k + 1) ++ [stageNextPrime (k + 1)] := by
    rcases k with _ | m
    · rfl
    · obtain ⟨p, hp_eq⟩ : ∃ p, stagePrimeList (m + 3) = stagePrimeList (m + 2) ++ [p] := ⟨_, rfl⟩
      unfold stageNextPrime stageMaxPrime
      rw [hp_eq, getLastD_append_singleton]
  refine ⟨happ, ?_⟩
  by_contra hle
  have hin := hall_s (stageNextPrime (k + 1)) hpr_next (Nat.le_of_not_gt hle)
  rw [happ] at hnod_s1
  exact (List.nodup_append.mp hnod_s1).2.2 _ hin _ (List.mem_singleton_self _) rfl

theorem rough_prime_divisor_ge_q1 {s n p : ℕ}
    (hs1 : 1 ≤ s) (h_cop : Nat.Coprime n (stagePrimorial s))
    (hp : Nat.Prime p) (hpn : p ∣ n) :
    stageNextPrime s ≤ p := by
  obtain ⟨_, _, _, _, hall_s1, _⟩ := stagePrimeList_inv (s + 1) (by linarith)
  by_contra hlt
  have hin_s1 := hall_s1 p hp (le_of_lt (Nat.lt_of_not_ge hlt))
  rw [(stagePrimeList_succ_append hs1).1] at hin_s1
  rcases List.mem_append.mp hin_s1 with hin_s | hsing
  · exact hp.not_dvd_one (h_cop.gcd_eq_one ▸ Nat.dvd_gcd hpn (List.dvd_prod hin_s))
  · exact Nat.ne_of_lt (Nat.lt_of_not_ge hlt) (List.mem_singleton.mp hsing)

private theorem prime_gt_q_ge_next {t p : ℕ} (ht1 : 1 ≤ t) (hp : Nat.Prime p)
    (hgt : stageMaxPrime t < p) :
    stageNextPrime t ≤ p := by
  obtain ⟨_, _, _, hmem_t, _, _⟩ := stagePrimeList_inv t ht1
  obtain ⟨_, _, _, _, hall_t1, _⟩ := stagePrimeList_inv (t + 1) (by linarith)
  by_contra hlt
  have hin_t1 := hall_t1 p hp (le_of_lt (Nat.lt_of_not_ge hlt))
  rw [(stagePrimeList_succ_append ht1).1] at hin_t1
  rcases List.mem_append.mp hin_t1 with hin_t | hsing
  · exact not_lt_of_ge (hmem_t p hin_t).2 hgt
  · exact Nat.ne_of_lt (Nat.lt_of_not_ge hlt) (List.mem_singleton.mp hsing)

/-- **Soundness of Pure Symbolic Stage-Selector Tower & Rescued Coset (`Step253a`, `0` hardcoded tables):** -/
theorem stagePrimeList_sound_and_inStageCoset_laws {s n : ℕ} (hs1 : 1 ≤ s) :
    (∀ p ∈ stagePrimeList s, Nat.Prime p) ∧
    Nat.Prime (stageNextPrime s) ∧
    (Nat.Prime n → inStageCoset s n) ∧
    (2 ≤ n → ¬ Nat.Prime n → inStageCoset s n →
      Nat.Coprime n (stagePrimorial s) ∧ stageNextPrime s ≤ n.minFac) := by
  obtain ⟨_, _, _, hmem_s, _, _⟩ := stagePrimeList_inv s hs1
  obtain ⟨_, _, _, _, _, hpr_next⟩ := stagePrimeList_inv (s + 1) (by linarith)
  refine ⟨fun p hp => (hmem_s p hp).1, hpr_next, ?_, ?_⟩
  · intro hn_pr
    rcases le_or_gt n (stageMaxPrime s) with hle | hgt
    · exact Or.inl ⟨hle, hn_pr⟩
    · refine Or.inr ⟨hgt, hn_pr.coprime_iff_not_dvd.mpr fun hdvd => ?_⟩
      exact not_lt_of_ge
        (hmem_s n ((prime_dvd_list_prod_iff hn_pr (fun p hp => (hmem_s p hp).1)).mp hdvd)).2 hgt
  · intro hn2 hnp hcos
    rcases hcos with ⟨_, hpr⟩ | ⟨_, hcop⟩
    · exact absurd hpr hnp
    · exact ⟨hcop, rough_prime_divisor_ge_q1 hs1 hcop (Nat.minFac_prime (by linarith)) (Nat.minFac_dvd n)⟩

private theorem stageNextPrime_eq_of_cutoff {s q : ℕ} (hs1 : 1 ≤ s)
    (hcut : PrimePulseGenerator.FactorialPrimorialGeneratorSource.IsNextPrimeAboveCutoff
      (stageMaxPrime s) q) :
    stageNextPrime s = q := by
  obtain ⟨hq_pr, hmax_lt_q, hno_mid⟩ := hcut
  obtain ⟨_, hmax_lt_next⟩ := stagePrimeList_succ_append hs1
  have hpr_next := (stagePrimeList_inv (s + 1) (by linarith)).2.2.2.2.2
  exact le_antisymm (prime_gt_q_ge_next hs1 hq_pr hmax_lt_q)
    (by by_contra hlt; exact hno_mid _ hmax_lt_next (Nat.lt_of_not_ge hlt) hpr_next)

private theorem stagePrimeList_six_eq : stagePrimeList 6 = [2, 3, 5, 7, 11, 13] := by
  have h5 : stagePrimeList 5 = [2, 3, 5, 7, 11] := rfl
  have hm5 : stageMaxPrime 5 = 11 := rfl
  have hn5 : stageNextPrime 5 = 13 := by
    apply stageNextPrime_eq_of_cutoff (by norm_num)
    rw [hm5]
    refine ⟨by norm_num, by norm_num, fun m hm11 hm13 => ?_⟩
    have hm12 : m = 12 := by linarith
    subst hm12; norm_num
  rw [(stagePrimeList_succ_append (s := 5) (by norm_num)).1, h5, hn5]; rfl

/-- **1D vs. 2D Bilateral Odd-MUR Coverage Monotonicity & `> 90%` (`< 1/10` Survival) Flattening Threshold (`s ≥ 6`):** -/
theorem stage_coverage_strict_antitone_and_ninety_pct_threshold {s : ℕ} :
    (2 ≤ s → bilateralOddMURSurvivalQ (s + 1) < bilateralOddMURSurvivalQ s) ∧
    (6 ≤ s → bilateralOddMURSurvivalQ s < (1 : ℚ) / 10) ∧
    (1 ≤ s → singleRailWheelSurvivalQ (s + 1) < singleRailWheelSurvivalQ s) := by
  have h_step : ∀ k : ℕ, 2 ≤ k →
      bilateralOddMURSurvivalQ (k + 1) < bilateralOddMURSurvivalQ k := by
    intro k hk2
    obtain ⟨happ, hmax_lt⟩ := stagePrimeList_succ_append (by linarith : 1 ≤ k)
    obtain ⟨_, _, h3_imp, hmem_k, _, _⟩ := stagePrimeList_inv k (by linarith)
    set q := stageNextPrime k
    have hq_gt3 : 3 < q := lt_of_le_of_lt (hmem_k 3 (h3_imp hk2)).2 hmax_lt
    have hq_not_er : q ∉ ((stagePrimeList k).toFinset).erase 2 := fun h =>
      not_lt_of_ge (hmem_k q (List.mem_toFinset.mp (Finset.mem_of_mem_erase h))).2 hmax_lt
    have hfin_eq : ((stagePrimeList (k + 1)).toFinset).erase 2 =
        insert q (((stagePrimeList k).toFinset).erase 2) := by
      ext x; simp only [happ, List.mem_toFinset, List.mem_append, List.mem_singleton, Finset.mem_erase, Finset.mem_insert]
      exact ⟨fun ⟨hx2, h⟩ => h.elim (fun hk => Or.inr ⟨hx2, hk⟩) Or.inl,
        fun h => h.elim (fun hxq => ⟨hxq ▸ by linarith, Or.inr hxq⟩) (fun ⟨hx2, hk⟩ => ⟨hx2, Or.inl hk⟩)⟩
    unfold bilateralOddMURSurvivalQ
    rw [hfin_eq, Finset.prod_insert hq_not_er]
    have hprod_pos : 0 < ∏ p ∈ ((stagePrimeList k).toFinset).erase 2, (((p - 2 : ℕ) : ℚ) / (p : ℚ)) :=
      Finset.prod_pos fun p hp => by
        have hp_pr := (hmem_k p (List.mem_toFinset.mp (Finset.mem_of_mem_erase hp))).1
        have hp3 : 3 ≤ p := lt_of_le_of_ne hp_pr.two_le (Finset.ne_of_mem_erase hp).symm
        exact div_pos (by exact_mod_cast Nat.sub_pos_of_lt (by linarith : 2 < p)) (by exact_mod_cast hp_pr.pos)
    have hfac_lt1 : (((q - 2 : ℕ) : ℚ) / (q : ℚ)) < 1 :=
      (div_lt_one (by exact_mod_cast (show 0 < q by linarith))).mpr (by exact_mod_cast Nat.sub_lt (by linarith) (by norm_num))
    simpa only [one_mul] using mul_lt_mul_of_pos_right hfac_lt1 hprod_pos
  have h_single : ∀ k : ℕ, 1 ≤ k →
      singleRailWheelSurvivalQ (k + 1) < singleRailWheelSurvivalQ k := by
    intro k hk1
    obtain ⟨happ, hmax_lt⟩ := stagePrimeList_succ_append hk1
    obtain ⟨_, h2_in, _, hmem_k, _, _⟩ := stagePrimeList_inv k hk1
    set q := stageNextPrime k
    have hq_gt2 : 2 < q := lt_of_le_of_lt (hmem_k 2 h2_in).2 hmax_lt
    have hq_not : q ∉ (stagePrimeList k).toFinset := fun h =>
      not_lt_of_ge (hmem_k q (List.mem_toFinset.mp h)).2 hmax_lt
    have hfin_eq : (stagePrimeList (k + 1)).toFinset = insert q (stagePrimeList k).toFinset := by
      ext x; simp only [happ, List.mem_toFinset, List.mem_append, List.mem_singleton, Finset.mem_insert, or_comm]
    unfold singleRailWheelSurvivalQ
    rw [hfin_eq, Finset.prod_insert hq_not]
    have hprod_pos : 0 < ∏ p ∈ (stagePrimeList k).toFinset, (((p - 1 : ℕ) : ℚ) / (p : ℚ)) :=
      Finset.prod_pos fun p hp => by
        have hp_pr := (hmem_k p (List.mem_toFinset.mp hp)).1
        exact div_pos (by exact_mod_cast Nat.sub_pos_of_lt hp_pr.one_lt) (by exact_mod_cast hp_pr.pos)
    have hfac_lt1 : (((q - 1 : ℕ) : ℚ) / (q : ℚ)) < 1 :=
      (div_lt_one (by exact_mod_cast (show 0 < q by linarith))).mpr (by exact_mod_cast Nat.sub_lt (by linarith) (by norm_num))
    simpa only [one_mul] using mul_lt_mul_of_pos_right hfac_lt1 hprod_pos
  refine ⟨h_step s, fun hs6 => ?_, h_single s⟩
  obtain ⟨d, rfl⟩ : ∃ d, s = 6 + d := ⟨s - 6, (Nat.add_sub_of_le hs6).symm⟩
  have hbase6 : bilateralOddMURSurvivalQ 6 < (1 : ℚ) / 10 := by
    unfold bilateralOddMURSurvivalQ; rw [stagePrimeList_six_eq]
    have hfin : (([2, 3, 5, 7, 11, 13] : List ℕ).toFinset).erase 2 = {3, 5, 7, 11, 13} := by
      ext x; simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false,
        Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun ⟨hne2, h⟩ => h.resolve_left hne2, fun h => by rcases h with rfl | rfl | rfl | rfl | rfl <;> norm_num⟩
    rw [hfin]; norm_num
  induction d with
  | zero => simpa using hbase6
  | succ d ih => rw [Nat.add_succ]; exact lt_trans (h_step (6 + d) (by linarith)) (ih (by linarith))

private theorem prod_primeSupport_pow_eDepth_eq {n : ℕ} (hn1 : 1 ≤ n) :
    (∏ p ∈ ExactSpecies.PrimeEX.DehydratingPrimeEx.primeSupportFinset n,
      p ^ Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n p) = n := by
  have hrt := ExactSpecies.PrimeEX.RehydratingPrimeEx.rehydrateValue_dehydrateNat_eq hn1
  unfold ExactSpecies.PrimeEX.RehydratingPrimeEx.rehydrateValue
    ExactSpecies.PrimeEX.RehydratingPrimeEx.rehydrateR
    ExactSpecies.PrimeEX.RehydratingPrimeEx.rehydrateS
    ExactSpecies.PrimeEX.RehydratingPrimeEx.rehydrateC at hrt
  rw [← Finset.prod_pow, ← Finset.prod_pow, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib] at hrt
  have hcongr :
      (∏ p ∈ (ExactSpecies.PrimeEX.DehydratingPrimeEx.dehydrateNat n).support,
        p ^ (ExactSpecies.PrimeEX.DehydratingPrimeEx.dehydrateNat n).linMap p *
          (p ^ (ExactSpecies.PrimeEX.DehydratingPrimeEx.dehydrateNat n).sqMap p) ^ 2 *
          (p ^ (ExactSpecies.PrimeEX.DehydratingPrimeEx.dehydrateNat n).cbMap p) ^ 3) =
      ∏ p ∈ ExactSpecies.PrimeEX.DehydratingPrimeEx.primeSupportFinset n,
        p ^ Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n p :=
    Finset.prod_congr rfl fun p _ =>
      ExactSpecies.PrimeEX.ExSquareExCubeAbsorbers.local_factors_prod_eq_pow p _
  exact hcongr.symm.trans hrt

private theorem classify5Tuple_facts (I : ExactSpecies.RSC_canonicalDefinitions.IndexedRSC5Tuple)
    (hs_le_j : I.s ≤ I.j) (hs_le_ell : I.s ≤ I.ell) (hj0_eq : I.j0 = I.j - I.s) :
    (ExactSpecies.ExactSpecies_canonicalDefinitions.classify5Tuple I = .P_B → 2 ≤ I.k) ∧
    (ExactSpecies.ExactSpecies_canonicalDefinitions.classify5Tuple I = .C_A → 1 ≤ I.ell) ∧
    (ExactSpecies.ExactSpecies_canonicalDefinitions.classify5Tuple I = .P_SQ → 1 ≤ I.k ∧ 1 ≤ I.j0) ∧
    ((I.k = 0 ∧ I.ell = 0 ∧ 1 ≤ I.j0) ↔
      (ExactSpecies.ExactSpecies_canonicalDefinitions.classify5Tuple I = .SQ_A ∨
       ExactSpecies.ExactSpecies_canonicalDefinitions.classify5Tuple I = .SQ_B ∨
       ExactSpecies.ExactSpecies_canonicalDefinitions.classify5Tuple I = .SQ_SQ)) ∧
    (I.k = 0 ∧ I.j0 = 0 ∧ 1 ≤ I.ell ∧ I.s = 0 →
      ExactSpecies.ExactSpecies_canonicalDefinitions.classify5Tuple I = .C_A ∨
      ExactSpecies.ExactSpecies_canonicalDefinitions.classify5Tuple I = .C_C) ∧
    (I.k = 0 ∧ I.j0 = 0 ∧ 1 ≤ I.ell ∧ 1 ≤ I.s →
      (I.ell = 1 →
        ExactSpecies.ExactSpecies_canonicalDefinitions.classify5Tuple I = .SQ_A_C_A ∨
        ExactSpecies.ExactSpecies_canonicalDefinitions.classify5Tuple I = .SQ_B_C_A) ∧
      (2 ≤ I.ell →
        ExactSpecies.ExactSpecies_canonicalDefinitions.classify5Tuple I = .C_C)) := by
  rcases I with ⟨k, j, j0, ell, c0, s, B⟩
  dsimp only at hs_le_j hs_le_ell hj0_eq ⊢
  have hjs : j - s + s = j := Nat.sub_add_cancel hs_le_j
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h; unfold ExactSpecies.ExactSpecies_canonicalDefinitions.classify5Tuple at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h; split_ifs at h
    rename_i h_not_u hj_ell hk_ne1
    have hk_ne0 : k ≠ 0 := fun hk0 => h_not_u ⟨⟨hk0, hj_ell.1⟩, hj_ell.2⟩
    rcases k with _ | _ | u
    · exact absurd rfl hk_ne0
    · exact absurd rfl hk_ne1
    · linarith
  · intro h; unfold ExactSpecies.ExactSpecies_canonicalDefinitions.classify5Tuple at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h; split_ifs at h; linarith
  · intro h; unfold ExactSpecies.ExactSpecies_canonicalDefinitions.classify5Tuple at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h; split_ifs at h
    rename_i _ h_not_je h_not_ke _ hell0
    have hs0 : s = 0 := by linarith
    exact ⟨Nat.pos_of_ne_zero (fun hk0 => h_not_ke ⟨hk0, hell0⟩),
      by linarith [Nat.pos_of_ne_zero (fun hj0 => h_not_je ⟨hj0, hell0⟩)]⟩
  · constructor
    · rintro ⟨rfl, rfl, hj0_pos⟩
      have hj_ne0 : j ≠ 0 := by linarith [Nat.sub_add_cancel hs_le_j]
      unfold ExactSpecies.ExactSpecies_canonicalDefinitions.classify5Tuple
      by_cases hj1 : j = 1 <;> by_cases hB1 : B = 1 <;> simp [hj_ne0, hj1, hB1]
    · have h_back : ∀ h_not_u : ¬ ((k = 0 ∧ j = 0) ∧ ell = 0),
          k = 0 ∧ ell = 0 → k = 0 ∧ ell = 0 ∧ 1 ≤ j0 := by
        rintro h_not_u ⟨hk0, hell0⟩
        exact ⟨hk0, hell0, by linarith [show s = 0 by linarith, Nat.pos_of_ne_zero (fun hj0 => h_not_u ⟨⟨hk0, hj0⟩, hell0⟩)]⟩
      rintro (h | h | h) <;> unfold ExactSpecies.ExactSpecies_canonicalDefinitions.classify5Tuple at h <;>
        simp only [Bool.and_eq_true, beq_iff_eq] at h <;> split_ifs at h
      · rename_i h1 _ h3 _ _; exact h_back h1 h3
      · rename_i h1 _ h3 _ _; exact h_back h1 h3
      · rename_i h1 _ h3 _; exact h_back h1 h3
  · rintro ⟨rfl, hj0_0, hell_pos, rfl⟩
    unfold ExactSpecies.ExactSpecies_canonicalDefinitions.classify5Tuple
    by_cases hell1 : ell = 1 <;> simp [show j = 0 by linarith, hj0_0, show ell ≠ 0 by linarith, hell1]
  · rintro ⟨rfl, hj0_0, hell_pos, hs_pos⟩
    refine ⟨fun hell1 => ?_, fun hell2 => ?_⟩ <;> unfold ExactSpecies.ExactSpecies_canonicalDefinitions.classify5Tuple
    · by_cases hB1 : B = 1 <;> simp [hj0_0, hell1, show s ≠ 0 by linarith, hB1]
    · simp [hj0_0, show ell ≠ 0 by linarith, show ell ≠ 1 by linarith]

/-- **Stage-`s` Composite Species First-Birth Pushouts (`ResearchConvoBisections.pdf` p. 32):** -/
theorem stage_rough_species_birth_pushouts {s n : ℕ}
    (hs1 : 1 ≤ s) (h2 : 2 ≤ n) (hnp : ¬ Nat.Prime n)
    (h_cop : Nat.Coprime n (stagePrimorial s)) :
    let q₁ := stageNextPrime s
    let q₂ := stageNextPrime (s + 1)
    let q₃ := stageNextPrime (s + 2)
    let sp := ExactSpecies.ExactSpecies_canonicalDefinitions.exactSpeciesOf n
    let I := ExactSpecies.RSC_canonicalDefinitions.indexedRSC5Of n
    q₁ ^ 2 ≤ n ∧
    (sp = .P_B → q₁ * q₂ ≤ n) ∧
    (sp = .C_A → q₁ ^ 3 ≤ n) ∧
    (sp = .P_SQ → q₁ ^ 2 * q₂ ≤ n) ∧
    (I.k = 3 ∧ I.j0 = 0 ∧ I.ell = 0 → q₁ * q₂ * q₃ ≤ n) := by
  dsimp only
  set q₁ := stageNextPrime s
  set q₂ := stageNextPrime (s + 1)
  set q₃ := stageNextPrime (s + 2)
  set I := ExactSpecies.RSC_canonicalDefinitions.indexedRSC5Of n
  have hsp_eq : ExactSpecies.ExactSpecies_canonicalDefinitions.exactSpeciesOf n =
      ExactSpecies.ExactSpecies_canonicalDefinitions.classify5Tuple I := rfl
  rw [hsp_eq]
  set S := ExactSpecies.PrimeEX.DehydratingPrimeEx.primeSupportFinset n
  have hn1 : 1 ≤ n := by linarith
  have hq₁_pr : Nat.Prime q₁ := (stagePrimeList_inv (s + 1) (by linarith)).2.2.2.2.2
  have hq12 : q₁ < q₂ := (stagePrimeList_succ_append (s := s + 1) (by linarith)).2
  have h_all_ge_q1 : ∀ p ∈ S, q₁ ≤ p := fun p hpS => by
    obtain ⟨hp_pr, hpn⟩ :=
      (Topologies.Domains.ExactExponentDomains_PrimeEx.mem_primeDivisorSupport_iff hn1).mp hpS
    exact rough_prime_divisor_ge_q1 hs1 h_cop hp_pr hpn
  have hm_ge : q₁ ≤ n.minFac :=
    rough_prime_divisor_ge_q1 hs1 h_cop (Nat.minFac_prime (by linarith)) (Nat.minFac_dvd n)
  have h_om := ExactSpecies.RSC_canonicalDefinitions.indexedRSC5_omega_and_bigOmega_conservation hn1
  dsimp only at h_om
  have hcf := classify5Tuple_facts I h_om.1 h_om.2.1 h_om.2.2.1
  have hsmall_eq : Topologies.Domains.ExactExponentDomains_PrimeEx.smallOmega n = S.card := rfl
  refine ⟨le_trans (Nat.pow_le_pow_left hm_ge 2) (Nat.minFac_sq_le_self (by linarith) hnp), ?_, ?_, ?_, ?_⟩
  · intro hsp_pb
    have hk2 : 2 ≤ I.k := hcf.1 hsp_pb
    have hcard_S : 1 < S.card := by linarith [h_om.2.2.2.2.1, hsmall_eq]
    obtain ⟨p₁, hp₁S, p₂, hp₂S, hne⟩ := Finset.one_lt_card.mp hcard_S
    obtain ⟨hp₁_pr, hp₁_dvd⟩ :=
      (Topologies.Domains.ExactExponentDomains_PrimeEx.mem_primeDivisorSupport_iff hn1).mp hp₁S
    obtain ⟨hp₂_pr, hp₂_dvd⟩ :=
      (Topologies.Domains.ExactExponentDomains_PrimeEx.mem_primeDivisorSupport_iff hn1).mp hp₂S
    have hprod_le : p₁ * p₂ ≤ n :=
      Nat.le_of_dvd hn1 (((Nat.coprime_primes hp₁_pr hp₂_pr).mpr hne).mul_dvd_of_dvd_of_dvd hp₁_dvd hp₂_dvd)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 := h_all_ge_q1 p₁ hp₁S
      exact le_trans (Nat.mul_le_mul h1 (prime_gt_q_ge_next (by linarith) hp₂_pr (lt_of_le_of_lt h1 hlt))) hprod_le
    · have h1 := h_all_ge_q1 p₂ hp₂S
      have h2 := prime_gt_q_ge_next (by linarith) hp₁_pr (lt_of_le_of_lt h1 hgt)
      exact le_trans (by rw [mul_comm]; exact Nat.mul_le_mul h2 h1) hprod_le
  · intro hsp_ca
    have hell_pos : 0 < I.ell := hcf.2.1 hsp_ca
    have hk_ell_def : I.ell = ∑ p ∈ S, ExactSpecies.PrimeEX.PrimeExDefinitions.cbExp
        (Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n p) := rfl
    obtain ⟨p, hpS, hcb_pos⟩ := Finset.sum_pos_iff.mp (hk_ell_def ▸ hell_pos)
    obtain ⟨hp_pr, _⟩ :=
      (Topologies.Domains.ExactExponentDomains_PrimeEx.mem_primeDivisorSupport_iff hn1).mp hpS
    set e := Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n p
    have he3 : 3 ≤ e := by
      linarith [(ExactSpecies.PrimeEX.PrimeExDefinitions.local_primeEx_reconstruct_and_exclusivity e).1]
    have hp3_le : p ^ 3 ≤ n := Nat.le_of_dvd hn1 (dvd_trans (pow_dvd_pow p he3)
      (Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec_spec hn1 hp_pr.two_le).1)
    exact le_trans (Nat.pow_le_pow_left (h_all_ge_q1 p hpS) 3) hp3_le
  · intro hsp_psq
    have hk_j0_pos : 0 < I.k ∧ 1 ≤ I.j0 := hcf.2.2.1 hsp_psq
    have hk_def : I.k = ∑ p ∈ S, ExactSpecies.PrimeEX.PrimeExDefinitions.linExp
        (Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n p) := rfl
    obtain ⟨p₁, hp₁S, hlin_pos⟩ := Finset.sum_pos_iff.mp (hk_def ▸ hk_j0_pos.1)
    have hex_sq : ∃ p₂ ∈ S,
        ExactSpecies.PrimeEX.PrimeExDefinitions.sharedInd
          (Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n p₂) <
        ExactSpecies.PrimeEX.PrimeExDefinitions.sqInd
          (Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n p₂) := by
      by_contra hall_not
      have hall_ge : ∀ p ∈ S,
          ExactSpecies.PrimeEX.PrimeExDefinitions.sqInd
            (Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n p) ≤
          ExactSpecies.PrimeEX.PrimeExDefinitions.sharedInd
            (Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n p) :=
        fun p hpS => Nat.le_of_not_lt fun hlt => hall_not ⟨p, hpS, hlt⟩
      have hj_le_s : I.j ≤ I.s := Finset.sum_le_sum hall_ge
      linarith [hj_le_s, h_om.2.2.1, Nat.sub_add_cancel h_om.1, hk_j0_pos.2]
    obtain ⟨p₂, hp₂S, hsq_strict⟩ := hex_sq
    set e₁ := Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n p₁
    set e₂ := Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n p₂
    have he₁_eq1 : e₁ = 1 := by
      have hrec₁ := ExactSpecies.PrimeEX.PrimeExDefinitions.local_primeEx_reconstruct_and_exclusivity e₁
      have hl1 : ExactSpecies.PrimeEX.PrimeExDefinitions.linExp e₁ = 1 := le_antisymm hrec₁.2.1 hlin_pos
      have hcb0 : ExactSpecies.PrimeEX.PrimeExDefinitions.cbExp e₁ = 0 := by
        have := hrec₁.2.2.2.1; rw [hl1, one_mul] at this; exact this
      have hsq0 : ExactSpecies.PrimeEX.PrimeExDefinitions.sqExp e₁ = 0 := by
        have := hrec₁.2.2.2.2.1; rw [hl1, one_mul] at this; exact this
      linarith [hrec₁.1]
    have he₂_ge2 : 2 ≤ e₂ := by
      have hsq_pos : 1 ≤ ExactSpecies.PrimeEX.PrimeExDefinitions.sqInd e₂ := by linarith
      have hsqExp_pos : 1 ≤ ExactSpecies.PrimeEX.PrimeExDefinitions.sqExp e₂ := by
        unfold ExactSpecies.PrimeEX.PrimeExDefinitions.sqInd
          Topologies.Domains.NaturalNumbers.natMin at hsq_pos
        by_contra h0; rw [Nat.eq_zero_of_not_pos h0] at hsq_pos; simp at hsq_pos
      linarith [(ExactSpecies.PrimeEX.PrimeExDefinitions.local_primeEx_reconstruct_and_exclusivity e₂).1]
    have hne12 : p₁ ≠ p₂ := fun heq => by subst heq; dsimp [e₁, e₂] at *; linarith
    obtain ⟨hp₁_pr, hp₁_dvd⟩ :=
      (Topologies.Domains.ExactExponentDomains_PrimeEx.mem_primeDivisorSupport_iff hn1).mp hp₁S
    obtain ⟨hp₂_pr, _⟩ :=
      (Topologies.Domains.ExactExponentDomains_PrimeEx.mem_primeDivisorSupport_iff hn1).mp hp₂S
    have hp₂_sq_dvd : p₂ ^ 2 ∣ n := dvd_trans (pow_dvd_pow p₂ he₂_ge2)
      (Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec_spec hn1 hp₂_pr.two_le).1
    have hprod_le : p₁ * p₂ ^ 2 ≤ n := Nat.le_of_dvd hn1
      ((((Nat.coprime_primes hp₁_pr hp₂_pr).mpr hne12).pow_right 2).mul_dvd_of_dvd_of_dvd hp₁_dvd hp₂_sq_dvd)
    rcases lt_or_gt_of_ne hne12 with hlt | hgt
    · have h1 := h_all_ge_q1 p₁ hp₁S
      have h2 := prime_gt_q_ge_next (by linarith) hp₂_pr (lt_of_le_of_lt h1 hlt)
      have hlt_sq : q₁ ^ 2 * q₂ < q₁ * q₂ ^ 2 := by
        have hp_pos : 0 < q₁ * q₂ := Nat.mul_pos hq₁_pr.pos (lt_trans hq₁_pr.pos hq12)
        calc q₁ ^ 2 * q₂ = (q₁ * q₂) * q₁ := by ring
          _ < (q₁ * q₂) * q₂ := Nat.mul_lt_mul_of_pos_left hq12 hp_pos
          _ = q₁ * q₂ ^ 2 := by ring
      exact le_of_lt (lt_of_lt_of_le hlt_sq (le_trans (Nat.mul_le_mul h1 (Nat.pow_le_pow_left h2 2)) hprod_le))
    · have h2 := h_all_ge_q1 p₂ hp₂S
      have h1 := prime_gt_q_ge_next (by linarith) hp₁_pr (lt_of_le_of_lt h2 hgt)
      calc
        q₁ ^ 2 * q₂ = q₂ * q₁ ^ 2 := mul_comm _ _
        _ ≤ p₁ * p₂ ^ 2 := Nat.mul_le_mul h1 (Nat.pow_le_pow_left h2 2)
        _ ≤ n := hprod_le
  · rintro ⟨hk3, hj0_0, hell0⟩
    have hcard3 : S.card = 3 := by linarith [h_om.2.2.2.2.1, hsmall_eq]
    have h_ne1 : S.Nonempty := Finset.card_pos.mp (by linarith)
    let p₁ := S.min' h_ne1
    have hp₁S : p₁ ∈ S := Finset.min'_mem S h_ne1
    have hcard_er1 : (S.erase p₁).card = 2 := by rw [Finset.card_erase_of_mem hp₁S, hcard3]
    obtain ⟨p₂, hp₂_er1, p₃, hp₃_er1, hne23⟩ := Finset.one_lt_card.mp (by linarith : 1 < (S.erase p₁).card)
    have hp₂S : p₂ ∈ S := Finset.mem_of_mem_erase hp₂_er1
    have hp₃S : p₃ ∈ S := Finset.mem_of_mem_erase hp₃_er1
    have hp1_lt_2 : p₁ < p₂ := lt_of_le_of_ne (Finset.min'_le S p₂ hp₂S) (Finset.ne_of_mem_erase hp₂_er1).symm
    have hp1_lt_3 : p₁ < p₃ := lt_of_le_of_ne (Finset.min'_le S p₃ hp₃S) (Finset.ne_of_mem_erase hp₃_er1).symm
    obtain ⟨hp₁_pr, hp₁_dvd⟩ := (Topologies.Domains.ExactExponentDomains_PrimeEx.mem_primeDivisorSupport_iff hn1).mp hp₁S
    obtain ⟨hp₂_pr, hp₂_dvd⟩ := (Topologies.Domains.ExactExponentDomains_PrimeEx.mem_primeDivisorSupport_iff hn1).mp hp₂S
    obtain ⟨hp₃_pr, hp₃_dvd⟩ := (Topologies.Domains.ExactExponentDomains_PrimeEx.mem_primeDivisorSupport_iff hn1).mp hp₃S
    have hdvd123 : p₁ * p₂ * p₃ ∣ n := by
      have hd12 := ((Nat.coprime_primes hp₁_pr hp₂_pr).mpr (Nat.ne_of_lt hp1_lt_2)).mul_dvd_of_dvd_of_dvd hp₁_dvd hp₂_dvd
      exact (Nat.Coprime.mul_left ((Nat.coprime_primes hp₁_pr hp₃_pr).mpr (Nat.ne_of_lt hp1_lt_3))
        ((Nat.coprime_primes hp₂_pr hp₃_pr).mpr hne23)).mul_dvd_of_dvd_of_dvd hd12 hp₃_dvd
    have h1 := h_all_ge_q1 p₁ hp₁S
    rcases lt_or_gt_of_ne hne23 with hlt23 | hgt23
    · have h2 := prime_gt_q_ge_next (by linarith) hp₂_pr (lt_of_le_of_lt h1 hp1_lt_2)
      have h3 := prime_gt_q_ge_next (by linarith) hp₃_pr (lt_of_le_of_lt h2 hlt23)
      exact le_trans (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3) (Nat.le_of_dvd hn1 hdvd123)
    · have h2 := prime_gt_q_ge_next (by linarith) hp₃_pr (lt_of_le_of_lt h1 hp1_lt_3)
      have h3 := prime_gt_q_ge_next (by linarith) hp₂_pr (lt_of_le_of_lt h2 hgt23)
      exact le_trans (by rw [mul_right_comm q₁ q₂ q₃]; exact Nat.mul_le_mul (Nat.mul_le_mul h1 h3) h2)
        (Nat.le_of_dvd hn1 hdvd123)

/-- **Clean-Room Cascading Combinatorial Exponent Staircase (`c * q^e ≤ N - 1 ↔ q^e ≤ (N - 1) / c`, `2026-10-12` §9):** -/
theorem cascading_exponent_staircase_antitone {N c₁ c₂ q₁ q₂ e : ℕ}
    (hc₁ : 1 ≤ c₁) (hc_le : c₁ ≤ c₂) (hq_le : q₁ ≤ q₂) :
    (c₁ * q₁ ^ e ≤ N - 1 ↔ q₁ ^ e ≤ (N - 1) / c₁) ∧
    (N - 1) / c₂ ≤ (N - 1) / c₁ ∧
    (c₂ * q₂ ^ e ≤ N - 1 → c₁ * q₁ ^ e ≤ N - 1) ∧
    (Topologies.Domains.NaturalNumbers.isqrtExec (N - 1) < q₁ → c₁ * q₁ ^ e ≤ N - 1 → e ≤ 1) := by
  refine ⟨by rw [Nat.le_div_iff_mul_le hc₁, mul_comm], Nat.div_le_div_left hc_le hc₁,
    fun h => le_trans (Nat.mul_le_mul hc_le (Nat.pow_le_pow_left hq_le e)) h, ?_⟩
  intro hsqrt hbound
  by_contra hgt1
  have he2 : 2 ≤ e := Nat.succ_le_of_lt (Nat.lt_of_not_ge hgt1)
  have hle_succ := Nat.succ_le_of_lt hsqrt
  have hsq_gt : N - 1 < q₁ * q₁ :=
    lt_of_lt_of_le (Topologies.Domains.NaturalNumbers.isqrtExec_spec (N - 1)).2
      (Nat.mul_le_mul hle_succ hle_succ)
  have hpow_ge : q₁ * q₁ ≤ c₁ * q₁ ^ e := by
    calc
      q₁ * q₁ = 1 * q₁ ^ 2 := by ring
      _ ≤ c₁ * q₁ ^ e := Nat.mul_le_mul hc₁ (Nat.pow_le_pow_right (by nlinarith) he2)
  linarith

/-- **`Step253b` Exact Model B Rank-1 Dichotomy & Artifact-1 Pure-Cube (`s = 0`) vs. Shared-Power (`s ≥ 1`) Split:** -/
theorem modelB_rank_one_dichotomy_and_cube_split {n : ℕ} (h2 : 2 ≤ n) :
    let I := ExactSpecies.RSC_canonicalDefinitions.indexedRSC5Of n
    let sp := ExactSpecies.ExactSpecies_canonicalDefinitions.exactSpeciesOf n
    (ExactSpecies.PseudoRSC_canonicalDefinitions.pseudoRankModelB I = 1 ↔
      (Nat.Prime n ∧ ¬ isPseudoSquare n) ∨ (¬ Nat.Prime n ∧ isPseudoSquare n)) ∧
    (isPseudoSquare n ↔ (sp = .SQ_A ∨ sp = .SQ_B ∨ sp = .SQ_SQ)) ∧
    (isPureCubeTower n → (sp = .C_A ∨ sp = .C_C) ∧ ∃ C : ℕ, 2 ≤ C ∧ n = C ^ 3) ∧
    (isSharedCubePower n →
      (I.ell = 1 → sp = .SQ_A_C_A ∨ sp = .SQ_B_C_A) ∧
      (2 ≤ I.ell → sp = .C_C)) := by
  dsimp only
  set I := ExactSpecies.RSC_canonicalDefinitions.indexedRSC5Of n
  have hsp_eq : ExactSpecies.ExactSpecies_canonicalDefinitions.exactSpeciesOf n =
      ExactSpecies.ExactSpecies_canonicalDefinitions.classify5Tuple I := rfl
  rw [hsp_eq]
  set S := ExactSpecies.PrimeEX.DehydratingPrimeEx.primeSupportFinset n
  have hn1 : 1 ≤ n := by linarith
  have h_om := ExactSpecies.RSC_canonicalDefinitions.indexedRSC5_omega_and_bigOmega_conservation hn1
  dsimp only at h_om
  have hrk := ExactSpecies.PseudoRSC_canonicalDefinitions.pseudoRankModelB_eq_one_iff_prime_or_chain2PseudoSquare h2
  change ExactSpecies.PseudoRSC_canonicalDefinitions.pseudoRankModelB I = 1 ↔
    Nat.Prime n ∨ (I.k = 0 ∧ I.ell = 0 ∧ 1 ≤ I.j0) at hrk
  have h_not_both : ¬ (Nat.Prime n ∧ isPseudoSquare n) := by
    rintro ⟨hp, _, hk0, _, hj0_pos⟩
    have hsub := Nat.sub_add_cancel h_om.1
    have hj_pos : 0 < I.j := by linarith [h_om.2.2.1]
    have hj_def : I.j = ∑ p ∈ S, ExactSpecies.PrimeEX.PrimeExDefinitions.sqInd
        (Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n p) := rfl
    obtain ⟨p, hpS, hsq_p⟩ := Finset.sum_pos_iff.mp (hj_def ▸ hj_pos)
    obtain ⟨hp_pr, hdvd_pn⟩ :=
      (Topologies.Domains.ExactExponentDomains_PrimeEx.mem_primeDivisorSupport_iff hn1).mp hpS
    have hpn_eq : p = n := (Nat.prime_dvd_prime_iff_eq hp_pr hp).mp hdvd_pn
    subst hpn_eq
    have he_ge2 : 2 ≤ Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec p p := by
      have hsqE_pos : 1 ≤ ExactSpecies.PrimeEX.PrimeExDefinitions.sqExp
          (Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec p p) := by
        unfold ExactSpecies.PrimeEX.PrimeExDefinitions.sqInd
          Topologies.Domains.NaturalNumbers.natMin at hsq_p
        by_contra h0; rw [Nat.eq_zero_of_not_pos h0] at hsq_p; simp at hsq_p
      linarith [(ExactSpecies.PrimeEX.PrimeExDefinitions.local_primeEx_reconstruct_and_exclusivity
        (Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec p p)).1]
    have hsq_dvd : p * p ∣ p := by
      simpa [sq] using dvd_trans (pow_dvd_pow p he_ge2)
        (Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec_spec hn1 hp.two_le).1
    nlinarith [Nat.le_of_dvd hn1 hsq_dvd, hp.two_le]
  have hcf := classify5Tuple_facts I h_om.1 h_om.2.1 h_om.2.2.1
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hrk]
    exact ⟨fun h => h.elim (fun hp => Or.inl ⟨hp, fun hps => h_not_both ⟨hp, hps⟩⟩)
        (fun hch2 => Or.inr ⟨fun hp => h_not_both ⟨hp, ⟨h2, hch2⟩⟩, ⟨h2, hch2⟩⟩),
      fun h => h.elim (fun h1 => Or.inl h1.1) (fun h2' => Or.inr h2'.2.2)⟩
  · unfold isPseudoSquare
    exact ⟨fun ⟨_, h⟩ => hcf.2.2.2.1.mp h, fun h => ⟨h2, hcf.2.2.2.1.mpr h⟩⟩
  · rintro ⟨_, hk0, hj0_0, hell_pos, hs0⟩
    have hj0 : I.j = 0 := by linarith [h_om.2.2.1, Nat.sub_add_cancel h_om.1]
    refine ⟨hcf.2.2.2.2.1 ⟨hk0, hj0_0, hell_pos, hs0⟩, ?_⟩
    have hj_def : I.j = ∑ p ∈ S, ExactSpecies.PrimeEX.PrimeExDefinitions.sqInd
        (Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n p) := rfl
    have hB0 : I.B = 0 := by
      have hall_sq0 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp (hj_def ▸ hj0)
      dsimp only [I, ExactSpecies.RSC_canonicalDefinitions.indexedRSC5Of]
      refine Finset.sum_eq_zero fun p hpS => ?_
      have hsi0 := hall_sq0 p hpS
      unfold ExactSpecies.PrimeEX.PrimeExDefinitions.sqInd
        Topologies.Domains.NaturalNumbers.natMin at hsi0
      by_contra hpos
      rw [Nat.sub_eq_zero_of_le (Nat.pos_of_ne_zero hpos), Nat.sub_zero] at hsi0
      norm_num at hsi0
    let C := ∏ p ∈ S, p
    have hn_eq_C3 : n = C ^ 3 := by
      rw [← prod_primeSupport_pow_eDepth_eq hn1]
      have hk_def : I.k = ∑ p ∈ S, _ := rfl
      have hB_def : I.B = ∑ p ∈ S, _ := rfl
      have hall_lin0 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp (hk_def ▸ hk0)
      have hall_sqE0 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp (hB_def ▸ hB0)
      have hprod_eq :
          (∏ p ∈ S, p ^ Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n p) =
          ∏ p ∈ S, p ^ 3 := by
        refine Finset.prod_congr rfl fun p hpS => ?_
        obtain ⟨hp_pr, hpn⟩ := (Topologies.Domains.ExactExponentDomains_PrimeEx.mem_primeDivisorSupport_iff hn1).mp hpS
        obtain ⟨_, hnot⟩ := Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec_spec hn1 hp_pr.two_le
        set e := Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n p
        have he_pos : 1 ≤ e := by
          by_contra h0; rw [Nat.eq_zero_of_not_pos h0, zero_add, pow_one] at hnot; exact hnot hpn
        have hrec := ExactSpecies.PrimeEX.PrimeExDefinitions.local_primeEx_reconstruct_and_exclusivity e
        have hcb_pos : 1 ≤ ExactSpecies.PrimeEX.PrimeExDefinitions.cbExp e :=
          Nat.pos_of_ne_zero fun hc0 => by linarith [hrec.1, hall_lin0 p hpS, hall_sqE0 p hpS]
        have he3 : e = 3 := by linarith [hrec.1, hrec.2.2.1, hcb_pos, hall_lin0 p hpS, hall_sqE0 p hpS]
        rw [he3]
      rw [hprod_eq, ← Finset.prod_pow]
    have hC2 : 2 ≤ C := by
      by_contra hlt2
      have hle1 : C ≤ 1 := by linarith
      have : C ^ 3 ≤ 1 ^ 3 := Nat.pow_le_pow_left hle1 3
      linarith
    exact ⟨C, hC2, hn_eq_C3⟩
  · rintro ⟨_, h⟩
    exact hcf.2.2.2.2.2 h

/-- **Square-Horizon Caterpillar Gait Guard (`ResearchConvoBisections.pdf` pp. 47–48, 74):** -/
theorem squareHorizonGaitSafe {x_lo n_slots p : ℕ}
    (_hx_odd : x_lo % 2 = 1) (hx3 : 3 ≤ x_lo)
    (hs1 : 1 ≤ n_slots) (hs_safe : n_slots ≤ maxSafeOddSlots x_lo) :
    let x_hi := x_lo + 2 * (n_slots - 1)
    x_hi < x_lo * x_lo ∧
    (x_lo ≤ p → p ≤ x_hi → Nat.Prime p → x_hi < p * p) := by
  dsimp only
  unfold maxSafeOddSlots at hs_safe
  have h2s : 2 * n_slots ≤ x_lo * x_lo - x_lo :=
    le_trans (Nat.mul_le_mul_left 2 hs_safe) (Nat.mul_div_le _ 2)
  have hx_le_sq : x_lo ≤ x_lo * x_lo := by nlinarith
  have hhi_lt : x_lo + 2 * (n_slots - 1) < x_lo * x_lo := by
    linarith [Nat.sub_add_cancel hs1, Nat.sub_add_cancel hx_le_sq]
  exact ⟨hhi_lt, fun hlo _ _ => lt_of_lt_of_le hhi_lt (Nat.mul_le_mul hlo hlo)⟩

theorem roughCoset_composite_minFac_gt_stage
    {N_s n : ℕ}
    (hn_rough : n ∈ roughCosetSlice (FactorialPrimorial_Anchor_Lighthouse.primorialLighthouse N_s) (Finset.Icc 2 n))
    (h2 : 2 ≤ n) (hnp : ¬ Nat.Prime n) :
    N_s < n.minFac ∧ (N_s + 1) ^ 2 ≤ n := by
  have hcop := (Finset.mem_filter.mp hn_rough).2
  have hm_pr : Nat.Prime n.minFac := Nat.minFac_prime (by linarith)
  have hgt : N_s < n.minFac := by
    by_contra hle
    exact hm_pr.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd (Nat.minFac_dvd n)
      ((PrimePulseGenerator.FactorialPrimorialGeneratorSource.prime_dvd_primorialUpTo_iff hm_pr).mpr
        (Nat.le_of_not_gt hle)))
  exact ⟨hgt, le_trans (Nat.pow_le_pow_left (Nat.succ_le_of_lt hgt) 2)
    (Nat.minFac_sq_le_self (by linarith) hnp)⟩

private theorem pow_bigOmega_le_of_min_prime {q n : ℕ} (hn1 : 1 ≤ n)
    (hq_le : ∀ p ∈ ExactSpecies.PrimeEX.DehydratingPrimeEx.primeSupportFinset n, q ≤ p) :
    q ^ Topologies.Domains.ExactExponentDomains_PrimeEx.bigOmega n ≤ n := by
  set S := ExactSpecies.PrimeEX.DehydratingPrimeEx.primeSupportFinset n
  have hn_prod :
      (∏ p ∈ S, p ^ Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n p) = n :=
    prod_primeSupport_pow_eDepth_eq hn1
  unfold Topologies.Domains.ExactExponentDomains_PrimeEx.bigOmega
  change q ^ (∑ p ∈ S, Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n p) ≤ n
  rw [← Finset.prod_pow_eq_pow_sum]
  conv_rhs => rw [← hn_prod]
  exact Finset.prod_le_prod fun p hpS => Nat.pow_le_pow_left (hq_le p hpS) _

/-- **Post-Cube-Root 10-Species Collapse (`IdeasConvoContinued.pdf` p. 5):** -/
theorem roughCoset_sub_cubic_pure_semiprime_or_sqa
    {N_s q_next n : ℕ}
    (hq_min : ∀ p : ℕ, Nat.Prime p → N_s < p → q_next ≤ p)
    (hn_cop : Nat.Coprime n (FactorialPrimorial_Anchor_Lighthouse.primorialLighthouse N_s))
    (h2 : 2 ≤ n) (hnp : ¬ Nat.Prime n) (h_sub_cb : n < q_next ^ 3) :
    ExactSpecies.ExactSpecies_canonicalDefinitions.exactSpeciesOf n = .SQ_A ∨
    (ExactSpecies.ExactSpecies_canonicalDefinitions.exactSpeciesOf n = .P_B ∧
     (ExactSpecies.RSC_canonicalDefinitions.indexedRSC5Of n).k = 2) := by
  have hn1 : 1 ≤ n := by linarith
  have hq_supp : ∀ p ∈ ExactSpecies.PrimeEX.DehydratingPrimeEx.primeSupportFinset n, q_next ≤ p := by
    intro p hpS
    obtain ⟨hp_pr, hpn⟩ :=
      (Topologies.Domains.ExactExponentDomains_PrimeEx.mem_primeDivisorSupport_iff hn1).mp hpS
    refine hq_min p hp_pr ?_
    by_contra hle
    exact hp_pr.not_dvd_one (hn_cop.gcd_eq_one ▸ Nat.dvd_gcd hpn
      ((PrimePulseGenerator.FactorialPrimorialGeneratorSource.prime_dvd_primorialUpTo_iff hp_pr).mpr
        (Nat.le_of_not_gt hle)))
  have hpow_le := pow_bigOmega_le_of_min_prime hn1 hq_supp
  have hm_pr : Nat.Prime n.minFac := Nat.minFac_prime (by linarith)
  have hm_in : n.minFac ∈ ExactSpecies.PrimeEX.DehydratingPrimeEx.primeSupportFinset n :=
    (Topologies.Domains.ExactExponentDomains_PrimeEx.mem_primeDivisorSupport_iff hn1).mpr
      ⟨hm_pr, Nat.minFac_dvd n⟩
  have hq_ge2 : 2 ≤ q_next := by
    by_contra hlt2; linarith [Nat.pow_le_pow_left (show q_next ≤ 1 by linarith) 3]
  have hbom_le2 : Topologies.Domains.ExactExponentDomains_PrimeEx.bigOmega n ≤ 2 := by
    by_contra hgt2
    linarith [Nat.pow_le_pow_right (by linarith : 1 ≤ q_next) (Nat.succ_le_of_lt (Nat.lt_of_not_ge hgt2))]
  set I := ExactSpecies.RSC_canonicalDefinitions.indexedRSC5Of n
  have h_om := ExactSpecies.RSC_canonicalDefinitions.indexedRSC5_omega_and_bigOmega_conservation hn1
  dsimp only at h_om
  have hsum_bom : I.k + 2 * I.B + 3 * I.ell ≤ 2 := h_om.2.2.2.2.2.2 ▸ hbom_le2
  have hell0 : I.ell = 0 := by linarith
  have hsp_eq : ExactSpecies.ExactSpecies_canonicalDefinitions.exactSpeciesOf n =
      ExactSpecies.ExactSpecies_canonicalDefinitions.classify5Tuple I := rfl
  rw [hsp_eq]
  rcases eq_or_lt_of_le (Nat.zero_le I.B) with hB0 | hB_pos
  · have hB_eq0 : I.B = 0 := hB0.symm
    have hj0 : I.j = 0 := by
      dsimp only [I, ExactSpecies.RSC_canonicalDefinitions.indexedRSC5Of] at hB_eq0 ⊢
      have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp hB_eq0
      refine Finset.sum_eq_zero fun p hpS => ?_
      unfold ExactSpecies.PrimeEX.PrimeExDefinitions.sqInd Topologies.Domains.NaturalNumbers.natMin
      rw [hall p hpS]; simp
    have hs0 : I.s = 0 := by linarith [h_om.2.1]
    have hj0_0 : I.j0 = 0 := by linarith [h_om.2.2.1, Nat.sub_add_cancel h_om.1]
    have hsmall_eq : Topologies.Domains.ExactExponentDomains_PrimeEx.smallOmega n =
        (ExactSpecies.PrimeEX.DehydratingPrimeEx.primeSupportFinset n).card := rfl
    have hk_ne0 : I.k ≠ 0 := fun hk0 =>
      absurd (Finset.card_pos.mpr ⟨n.minFac, hm_in⟩) (by linarith [h_om.2.2.2.2.1, hsmall_eq])
    have hk_ne1 : I.k ≠ 1 := fun hk1 => by
      have hrk1 : ExactSpecies.PseudoRSC_canonicalDefinitions.pseudoRankModelB I = 1 := by
        unfold ExactSpecies.PseudoRSC_canonicalDefinitions.pseudoRankModelB Topologies.Domains.NaturalNumbers.natMin
        simp [hk1, hB_eq0, hell0]
      have hiff := ExactSpecies.PseudoRSC_canonicalDefinitions.pseudoRankModelB_eq_one_iff_prime_or_chain2PseudoSquare h2
      change ExactSpecies.PseudoRSC_canonicalDefinitions.pseudoRankModelB I = 1 ↔
        Nat.Prime n ∨ (I.k = 0 ∧ I.ell = 0 ∧ 1 ≤ I.j0) at hiff
      rcases hiff.mp hrk1 with hp_n | ⟨hk0', _, _⟩
      · exact hnp hp_n
      · linarith
    have hk2 : I.k = 2 := by
      rcases hk_eq : I.k with _ | _ | _ | u
      · exact absurd hk_eq hk_ne0
      · exact absurd hk_eq hk_ne1
      · rfl
      · rw [hk_eq] at hsum_bom; linarith
    right; refine ⟨?_, hk2⟩
    unfold ExactSpecies.ExactSpecies_canonicalDefinitions.classify5Tuple; rw [hk2, hj0, hell0]; rfl
  · have hB1 : I.B = 1 := by linarith
    have hk0 : I.k = 0 := by linarith
    have hj1 : I.j = 1 := by
      have hj_le_B : I.j ≤ I.B := by
        dsimp only [I, ExactSpecies.RSC_canonicalDefinitions.indexedRSC5Of]
        refine Finset.sum_le_sum fun p _ => ?_
        unfold ExactSpecies.PrimeEX.PrimeExDefinitions.sqInd Topologies.Domains.NaturalNumbers.natMin
        rcases le_or_gt 1 (ExactSpecies.PrimeEX.PrimeExDefinitions.sqExp _) with h | h
        · rw [Nat.sub_eq_zero_of_le h, Nat.sub_zero]; exact h
        · rw [Nat.sub_sub_self (le_of_lt h)]
      have hj_pos : 1 ≤ I.j := by
        dsimp only [I, ExactSpecies.RSC_canonicalDefinitions.indexedRSC5Of] at hB1 ⊢
        obtain ⟨p, hpS, hsqE_pos⟩ := Finset.sum_pos_iff.mp (show 0 < _ by rw [hB1]; norm_num)
        refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨p, hpS, ?_⟩
        unfold ExactSpecies.PrimeEX.PrimeExDefinitions.sqInd Topologies.Domains.NaturalNumbers.natMin
        rw [Nat.sub_eq_zero_of_le (Nat.succ_le_of_lt hsqE_pos), Nat.sub_zero]; norm_num
      linarith
    left; unfold ExactSpecies.ExactSpecies_canonicalDefinitions.classify5Tuple; rw [hk0, hj1, hB1, hell0]; rfl

/-- **`P(n+1)` Version 16 (`OEIS F0238` — Prime-Successor Cubic-Cutoff Criterion `↔` Equivalence):** -/
theorem prime_successor_cubic_cutoff_iff {z q E : ℕ}
    (hz2 : 2 ≤ z) (_hE6 : 6 ≤ E) (_hEven : E % 2 = 0)
    (hq_next : PrimePulseGenerator.FactorialPrimorialGeneratorSource.IsNextPrimeAboveCutoff z q) :
    (∀ n ∈ roughCosetSlice (FactorialPrimorial_Anchor_Lighthouse.primorialLighthouse z) (Finset.Icc 3 (E - 3)),
      Topologies.Domains.ExactExponentDomains_PrimeEx.bigOmega n ≤ 2) ↔
    E - 3 < q ^ 3 := by
  obtain ⟨hq_pr, hz_lt_q, hno_mid⟩ := hq_next
  have hq3 : 3 ≤ q := by linarith
  refine ⟨fun hall => ?_, fun hlt_cb n hn_mem => ?_⟩
  · by_contra hge
    have hq3_ge27 : 27 ≤ q ^ 3 := Nat.pow_le_pow_left hq3 3
    have hcop_qW : Nat.Coprime q (FactorialPrimorial_Anchor_Lighthouse.primorialLighthouse z) :=
      hq_pr.coprime_iff_not_dvd.mpr fun hdvd => by
        linarith [(PrimePulseGenerator.FactorialPrimorialGeneratorSource.prime_dvd_primorialUpTo_iff hq_pr).mp hdvd]
    have hbom_le2 := hall (q ^ 3) (Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨by linarith, Nat.le_of_not_lt hge⟩, hcop_qW.pow_left 3⟩)
    have hsupp_q3 : Topologies.Domains.ExactExponentDomains_PrimeEx.primeDivisorSupport (q ^ 3) = {q} := by
      ext r; rw [Topologies.Domains.ExactExponentDomains_PrimeEx.mem_primeDivisorSupport_iff (by linarith), Finset.mem_singleton]
      exact ⟨fun ⟨hr_pr, hdvd⟩ => (Nat.prime_dvd_prime_iff_eq hr_pr hq_pr).mp (hr_pr.dvd_of_dvd_pow hdvd),
        by rintro rfl; exact ⟨hq_pr, dvd_pow_self _ (by norm_num : 3 ≠ 0)⟩⟩
    obtain ⟨hd, hnot⟩ := Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec_spec (n := q ^ 3) (p := q) (by linarith) hq_pr.two_le
    have he_q3 : Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec (q ^ 3) q = 3 := by
      apply le_antisymm
      · by_contra hgt
        have h4 : q ^ 4 ∣ q ^ 3 := dvd_trans (pow_dvd_pow q (Nat.succ_le_of_lt (Nat.lt_of_not_ge hgt))) hd
        linarith [Nat.le_of_dvd (by linarith) h4, Nat.pow_lt_pow_right (by linarith : 1 < q) (by norm_num : 3 < 4)]
      · by_contra hlt3; exact hnot (pow_dvd_pow q (Nat.succ_le_of_lt (Nat.lt_of_not_ge hlt3)))
    unfold Topologies.Domains.ExactExponentDomains_PrimeEx.bigOmega at hbom_le2
    rw [hsupp_q3, Finset.sum_singleton, he_q3] at hbom_le2; norm_num at hbom_le2
  · obtain ⟨hn_icc, hn_cop⟩ := Finset.mem_filter.mp hn_mem
    obtain ⟨hn3, hn_hi⟩ := Finset.mem_Icc.mp hn_icc
    have hn1 : 1 ≤ n := by linarith
    have hq_supp : ∀ p ∈ ExactSpecies.PrimeEX.DehydratingPrimeEx.primeSupportFinset n, q ≤ p := fun p hpS => by
      obtain ⟨hp_pr, hpn⟩ := (Topologies.Domains.ExactExponentDomains_PrimeEx.mem_primeDivisorSupport_iff hn1).mp hpS
      have hgt : z < p := by
        by_contra hle
        exact hp_pr.not_dvd_one (hn_cop.gcd_eq_one ▸ Nat.dvd_gcd hpn
          ((PrimePulseGenerator.FactorialPrimorialGeneratorSource.prime_dvd_primorialUpTo_iff hp_pr).mpr (Nat.le_of_not_gt hle)))
      by_contra hlt_q; exact hno_mid p hgt (Nat.lt_of_not_ge hlt_q) hp_pr
    by_contra hgt2
    linarith [pow_bigOmega_le_of_min_prime hn1 hq_supp,
      Nat.pow_le_pow_right (by linarith : 1 ≤ q) (Nat.succ_le_of_lt (Nat.lt_of_not_ge hgt2))]

end

end ExactFlickerTheorem.FlickerWaveform.NumberLine_ObstructionDensity_Bisection
