module

public import Goldbach.ValidGoldbachEvenRules
public import LimitsAndBounds.Shield_AntiShield.AntiShieldCountercaseCover

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.CountercaseGoldbachRules

@[expose] public section

attribute [local instance 10] Classical.propDecidable

/-- **`Step253c` Addition-Only Five-Population Peano Turnover Ledger (`ResearchConvoBisections.pdf` pp. 65–66, 75):**
    Tracks lower-prime carrier `I_m = {3 ≤ p ≤ m | Nat.Prime p}` stepping from midpoint `m` to `N` (`m < N`)
    in pure `ℕ` (zero signed `ℤ` subtraction!), splitting newly-blocked and newly-released channels by stage wheel `W_s`: -/
structure PeanoFivePopulationLedger (W_s m N : ℕ) where
  winPrev      : Finset ℕ  -- p ∈ I_m with Nat.Prime (2m - p)
  winCurr      : Finset ℕ  -- p ∈ I_N with Nat.Prime (2N - p)
  retainedTwin : Finset ℕ  -- p ∈ I_m ∩ I_N with BOTH 2m - p and 2N - p prime (twin upper pair at N = m + 1!)
  relRough     : Finset ℕ  -- p ∈ I_m ∩ I_N: 2m - p composite, 2N - p prime, Coprime (2N - p) W_s
  relWheel     : Finset ℕ  -- p ∈ I_m ∩ I_N: 2m - p composite, 2N - p prime, ¬ Coprime (2N - p) W_s
  blkRough     : Finset ℕ  -- p ∈ I_m ∩ I_N: 2m - p prime, 2N - p composite, Coprime (2N - p) W_s
  blkWheel     : Finset ℕ  -- p ∈ I_m ∩ I_N: 2m - p prime, 2N - p composite, ¬ Coprime (2N - p) W_s
  entrantWin   : Finset ℕ  -- p ∈ I_N \ I_m with Nat.Prime (2N - p) (= ∅ when N = m + 1 and ¬ Nat.Prime N)
  exitWin      : Finset ℕ  -- p ∈ I_m \ I_N with Nat.Prime (2m - p) (= ∅ when m < N)

/-- **Concrete `Step253c` Five-Population Peano Ledger Builder (`v1.7.0` Repair 2):** -/
noncomputable def buildPeanoFivePopulationLedger (W_s m N : ℕ) :
    PeanoFivePopulationLedger W_s m N :=
  let I_m := (Finset.Icc 3 m).filter Nat.Prime
  let I_N := (Finset.Icc 3 N).filter Nat.Prime
  let I_both := I_m ∩ I_N
  { winPrev := I_m.filter (fun p => Nat.Prime (2 * m - p))
    winCurr := I_N.filter (fun p => Nat.Prime (2 * N - p))
    retainedTwin := I_both.filter (fun p => Nat.Prime (2 * m - p) ∧ Nat.Prime (2 * N - p))
    relRough := I_both.filter (fun p => ¬ Nat.Prime (2 * m - p) ∧ Nat.Prime (2 * N - p) ∧ Nat.Coprime (2 * N - p) W_s)
    relWheel := I_both.filter (fun p => ¬ Nat.Prime (2 * m - p) ∧ Nat.Prime (2 * N - p) ∧ ¬ Nat.Coprime (2 * N - p) W_s)
    blkRough := I_both.filter (fun p => Nat.Prime (2 * m - p) ∧ ¬ Nat.Prime (2 * N - p) ∧ Nat.Coprime (2 * N - p) W_s)
    blkWheel := I_both.filter (fun p => Nat.Prime (2 * m - p) ∧ ¬ Nat.Prime (2 * N - p) ∧ ¬ Nat.Coprime (2 * N - p) W_s)
    entrantWin := (I_N \ I_m).filter (fun p => Nat.Prime (2 * N - p))
    exitWin := (I_m \ I_N).filter (fun p => Nat.Prime (2 * m - p)) }

theorem no_goldbach_forces_antiShield_and_total_subHalf_obstruction
    {M : ℕ} (hM : 3 ≤ M)
    (h_no : ¬ Nonempty (limits.PrimeToPrimeComplementRelationships.GoldbachPrimePair (2 * M))) :
    LimitsAndBounds.Shield_AntiShield.AntiShieldCountercaseCover.AntiShieldCountercase M ∧
    (∀ r ∈ limits.MidpointToPrimeComplementRelationships.subHalfLowerPrimeRadii M,
      LimitsAndBounds.CompositeKnowledgeRules.IsProperComposite (M + r)) := by
  have hres : LimitsAndBounds.Shield_AntiShield.AntiShieldCountercaseCover.ResidualMidpoint M :=
    (ValidGoldbachEvenRules.goldbach_or_residualMidpoint hM).resolve_left h_no
  refine ⟨⟨hres, ?_⟩, ?_⟩
  · intro p hp hp3 hpM hp_mir
    apply h_no
    have hsub : 2 * M - p + p = 2 * M := Nat.sub_add_cancel (by linarith)
    exact ⟨{
      p₁ := p
      p₂ := 2 * M - p
      hp₁ := hp
      hp₂ := hp_mir
      h_le := by linarith
      h_sum := by linarith
    }⟩
  · intro r hr
    obtain ⟨h2r, hp_lo, _, _⟩ :=
      limits.MidpointToPrimeComplementRelationships.mem_subHalfLowerPrimeRadii_two_mul_lt_and_coprime hr
    refine ⟨by linarith, fun hp_hi => h_no ?_⟩
    obtain ⟨G, _, _⟩ :=
      limits.PrimeToPrimeComplementRelationships.goldbachPrimePair_of_mur_radius
        (by linarith) hp_lo hp_hi
    exact ⟨G⟩

/-- **`Step253c` Unconditional Single-Step Peano Owner Escape (`gcd(2m - p, 2(m+1) - p) = 1`):** -/
theorem peano_single_step_unconditional_owner_escape
    {m p : ℕ} (hp_odd : p % 2 = 1) (hp_lt : p < 2 * m) :
    2 * (m + 1) - p = (2 * m - p) + 2 ∧
    Nat.Coprime (2 * m - p) (2 * (m + 1) - p) := by
  have hsub : 2 * m - p + p = 2 * m := Nat.sub_add_cancel (le_of_lt hp_lt)
  have hstep : 2 * (m + 1) - p = (2 * m - p) + 2 :=
    Nat.sub_eq_of_eq_add (by linarith)
  have hdiff_odd : (2 * m - p) % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one (2 * m - p) with h0 | h1
    · exfalso
      have hm := congrArg (· % 2) hsub
      rw [Nat.add_mod, h0, hp_odd, Nat.mul_mod_right] at hm
      norm_num at hm
    · exact h1
  have hcop2 : Nat.Coprime (2 * m - p) 2 :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr fun h2d => by
      rw [Nat.mod_eq_zero_of_dvd h2d] at hdiff_odd; norm_num at hdiff_odd).symm
  refine ⟨hstep, ?_⟩
  rw [hstep]
  exact (Nat.coprime_self_add_right (m := 2 * m - p) (n := 2)).mpr hcop2

/-- **`v1.7.0` Repair 2: Exact Five-Population Membership, Pairwise-Disjoint Unions & Single-Step Owner-Escape Trace:** -/
theorem buildPeanoFivePopulationLedger_membership_and_disjoint_unions
    (W_s m N : ℕ) :
    let L := buildPeanoFivePopulationLedger W_s m N
    let I_m := (Finset.Icc 3 m).filter Nat.Prime
    let I_N := (Finset.Icc 3 N).filter Nat.Prime
    (∀ p, p ∈ L.retainedTwin ↔ p ∈ I_m ∩ I_N ∧ Nat.Prime (2 * m - p) ∧ Nat.Prime (2 * N - p)) ∧
    (∀ p, p ∈ L.relRough ↔ p ∈ I_m ∩ I_N ∧ ¬ Nat.Prime (2 * m - p) ∧ Nat.Prime (2 * N - p) ∧ Nat.Coprime (2 * N - p) W_s) ∧
    (∀ p, p ∈ L.relWheel ↔ p ∈ I_m ∩ I_N ∧ ¬ Nat.Prime (2 * m - p) ∧ Nat.Prime (2 * N - p) ∧ ¬ Nat.Coprime (2 * N - p) W_s) ∧
    (∀ p, p ∈ L.blkRough ↔ p ∈ I_m ∩ I_N ∧ Nat.Prime (2 * m - p) ∧ ¬ Nat.Prime (2 * N - p) ∧ Nat.Coprime (2 * N - p) W_s) ∧
    (∀ p, p ∈ L.blkWheel ↔ p ∈ I_m ∩ I_N ∧ Nat.Prime (2 * m - p) ∧ ¬ Nat.Prime (2 * N - p) ∧ ¬ Nat.Coprime (2 * N - p) W_s) ∧
    (∀ p, p ∈ L.entrantWin ↔ p ∈ I_N \ I_m ∧ Nat.Prime (2 * N - p)) ∧
    (∀ p, p ∈ L.exitWin ↔ p ∈ I_m \ I_N ∧ Nat.Prime (2 * m - p)) ∧
    (Disjoint L.retainedTwin L.relRough ∧
      Disjoint (L.retainedTwin ∪ L.relRough) L.relWheel ∧
      Disjoint (L.retainedTwin ∪ L.relRough ∪ L.relWheel) L.entrantWin ∧
      L.winCurr = L.retainedTwin ∪ L.relRough ∪ L.relWheel ∪ L.entrantWin) ∧
    (Disjoint L.retainedTwin L.blkRough ∧
      Disjoint (L.retainedTwin ∪ L.blkRough) L.blkWheel ∧
      Disjoint (L.retainedTwin ∪ L.blkRough ∪ L.blkWheel) L.exitWin ∧
      L.winPrev = L.retainedTwin ∪ L.blkRough ∪ L.blkWheel ∪ L.exitWin) ∧
    (N = m + 1 → ∀ p ∈ L.blkRough ∪ L.blkWheel ∪ L.relRough ∪ L.relWheel,
      2 * (m + 1) - p = (2 * m - p) + 2 ∧
      Nat.Coprime (2 * m - p) (2 * (m + 1) - p)) := by
  dsimp only [buildPeanoFivePopulationLedger]
  set I_m := (Finset.Icc 3 m).filter Nat.Prime
  set I_N := (Finset.Icc 3 N).filter Nat.Prime
  refine ⟨fun _ => Finset.mem_filter, fun _ => Finset.mem_filter, fun _ => Finset.mem_filter,
    fun _ => Finset.mem_filter, fun _ => Finset.mem_filter, fun _ => Finset.mem_filter,
    fun _ => Finset.mem_filter, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · exact Finset.disjoint_left.mpr fun p h1 h2 =>
        (Finset.mem_filter.mp h2).2.1 (Finset.mem_filter.mp h1).2.1
    · refine Finset.disjoint_left.mpr fun p h12 h3 => ?_
      obtain ⟨_, hnp, _, hn_cop⟩ := Finset.mem_filter.mp h3
      rcases Finset.mem_union.mp h12 with h1 | h2
      · exact hnp (Finset.mem_filter.mp h1).2.1
      · exact hn_cop (Finset.mem_filter.mp h2).2.2.2
    · refine Finset.disjoint_left.mpr fun p h123 h4 => ?_
      have hnot_m := (Finset.mem_sdiff.mp (Finset.mem_filter.mp h4).1).2
      rcases Finset.mem_union.mp h123 with h12 | h3
      · rcases Finset.mem_union.mp h12 with h1 | h2
        · exact hnot_m (Finset.mem_inter.mp (Finset.mem_filter.mp h1).1).1
        · exact hnot_m (Finset.mem_inter.mp (Finset.mem_filter.mp h2).1).1
      · exact hnot_m (Finset.mem_inter.mp (Finset.mem_filter.mp h3).1).1
    · ext p
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_inter, Finset.mem_sdiff]
      constructor
      · rintro ⟨hpN, hp2N⟩
        by_cases hpm : p ∈ I_m
        · by_cases hp2m : Nat.Prime (2 * m - p)
          · exact Or.inl (Or.inl (Or.inl ⟨⟨hpm, hpN⟩, hp2m, hp2N⟩))
          · by_cases hcop : Nat.Coprime (2 * N - p) W_s
            · exact Or.inl (Or.inl (Or.inr ⟨⟨hpm, hpN⟩, hp2m, hp2N, hcop⟩))
            · exact Or.inl (Or.inr ⟨⟨hpm, hpN⟩, hp2m, hp2N, hcop⟩)
        · exact Or.inr ⟨⟨hpN, hpm⟩, hp2N⟩
      · rintro (((⟨⟨_, hpN⟩, _, hp2N⟩ | ⟨⟨_, hpN⟩, _, hp2N, _⟩) | ⟨⟨_, hpN⟩, _, hp2N, _⟩) | ⟨⟨hpN, _⟩, hp2N⟩) <;>
          exact ⟨hpN, hp2N⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · exact Finset.disjoint_left.mpr fun p h1 h2 =>
        (Finset.mem_filter.mp h2).2.2.1 (Finset.mem_filter.mp h1).2.2
    · refine Finset.disjoint_left.mpr fun p h12 h3 => ?_
      obtain ⟨_, _, hnp, hn_cop⟩ := Finset.mem_filter.mp h3
      rcases Finset.mem_union.mp h12 with h1 | h2
      · exact hnp (Finset.mem_filter.mp h1).2.2
      · exact hn_cop (Finset.mem_filter.mp h2).2.2.2
    · refine Finset.disjoint_left.mpr fun p h123 h4 => ?_
      have hnot_N := (Finset.mem_sdiff.mp (Finset.mem_filter.mp h4).1).2
      rcases Finset.mem_union.mp h123 with h12 | h3
      · rcases Finset.mem_union.mp h12 with h1 | h2
        · exact hnot_N (Finset.mem_inter.mp (Finset.mem_filter.mp h1).1).2
        · exact hnot_N (Finset.mem_inter.mp (Finset.mem_filter.mp h2).1).2
      · exact hnot_N (Finset.mem_inter.mp (Finset.mem_filter.mp h3).1).2
    · ext p
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_inter, Finset.mem_sdiff]
      constructor
      · rintro ⟨hpm, hp2m⟩
        by_cases hpN : p ∈ I_N
        · by_cases hp2N : Nat.Prime (2 * N - p)
          · exact Or.inl (Or.inl (Or.inl ⟨⟨hpm, hpN⟩, hp2m, hp2N⟩))
          · by_cases hcop : Nat.Coprime (2 * N - p) W_s
            · exact Or.inl (Or.inl (Or.inr ⟨⟨hpm, hpN⟩, hp2m, hp2N, hcop⟩))
            · exact Or.inl (Or.inr ⟨⟨hpm, hpN⟩, hp2m, hp2N, hcop⟩)
        · exact Or.inr ⟨⟨hpm, hpN⟩, hp2m⟩
      · rintro (((⟨⟨hpm, _⟩, hp2m, _⟩ | ⟨⟨hpm, _⟩, hp2m, _, _⟩) | ⟨⟨hpm, _⟩, hp2m, _, _⟩) | ⟨⟨hpm, _⟩, hp2m⟩) <;>
          exact ⟨hpm, hp2m⟩
  · intro _ p hp_u
    have hpm : p ∈ I_m := by
      rcases Finset.mem_union.mp hp_u with h123 | h4
      · rcases Finset.mem_union.mp h123 with h12 | h3
        · rcases Finset.mem_union.mp h12 with h1 | h2
          · exact (Finset.mem_inter.mp (Finset.mem_filter.mp h1).1).1
          · exact (Finset.mem_inter.mp (Finset.mem_filter.mp h2).1).1
        · exact (Finset.mem_inter.mp (Finset.mem_filter.mp h3).1).1
      · exact (Finset.mem_inter.mp (Finset.mem_filter.mp h4).1).1
    obtain ⟨hp_icc, hpp⟩ := Finset.mem_filter.mp hpm
    obtain ⟨hp3, hple⟩ := Finset.mem_Icc.mp hp_icc
    have hp_odd : p % 2 = 1 := by
      rcases Nat.mod_two_eq_zero_or_one p with h0 | h1
      · exfalso
        have h2 := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hpp).mp (Nat.dvd_of_mod_eq_zero h0)
        linarith
      · exact h1
    exact peano_single_step_unconditional_owner_escape hp_odd (by linarith)

/-- **`Step253c` Exact `ℕ` Five-Population Peano Conservation (`ResearchConvoBisections.pdf` p. 75):** -/
theorem peano_five_population_winner_conservation
    {W_s m N : ℕ} (_hW : 2 ≤ W_s) (_hm : 3 ≤ m) (h_le : m ≤ N) :
    ∃ L : PeanoFivePopulationLedger W_s m N,
      L.winPrev = ((Finset.Icc 3 m).filter Nat.Prime).filter (fun p => Nat.Prime (2 * m - p)) ∧
      L.winCurr = ((Finset.Icc 3 N).filter Nat.Prime).filter (fun p => Nat.Prime (2 * N - p)) ∧
      L.winCurr.card = L.retainedTwin.card + L.relRough.card + L.relWheel.card + L.entrantWin.card ∧
      L.winCurr.card + L.blkRough.card + L.blkWheel.card + L.exitWin.card =
        L.winPrev.card + L.relRough.card + L.relWheel.card + L.entrantWin.card ∧
      (N = m + 1 → ¬ Nat.Prime N → L.entrantWin = ∅ ∧ L.exitWin = ∅) := by
  let L := buildPeanoFivePopulationLedger W_s m N
  have hb := buildPeanoFivePopulationLedger_membership_and_disjoint_unions W_s m N
  obtain ⟨hd_c1, hd_c2, hd_c3, h_curr_u⟩ := hb.2.2.2.2.2.2.2.1
  obtain ⟨hd_p1, hd_p2, hd_p3, h_prev_u⟩ := hb.2.2.2.2.2.2.2.2.1
  have hcard_curr : L.winCurr.card =
      L.retainedTwin.card + L.relRough.card + L.relWheel.card + L.entrantWin.card := by
    rw [h_curr_u, Finset.card_union_of_disjoint hd_c3,
      Finset.card_union_of_disjoint hd_c2, Finset.card_union_of_disjoint hd_c1]
  have hcard_prev : L.winPrev.card =
      L.retainedTwin.card + L.blkRough.card + L.blkWheel.card + L.exitWin.card := by
    rw [h_prev_u, Finset.card_union_of_disjoint hd_p3,
      Finset.card_union_of_disjoint hd_p2, Finset.card_union_of_disjoint hd_p1]
  refine ⟨L, rfl, rfl, hcard_curr, by linarith, fun hN_eq hnot_p => ?_⟩
  refine ⟨?_, ?_⟩
  · apply Finset.eq_empty_iff_forall_notMem.mpr
    intro p hp
    obtain ⟨hp_sdiff, _⟩ := Finset.mem_filter.mp hp
    obtain ⟨hp_N, hp_not_m⟩ := Finset.mem_sdiff.mp hp_sdiff
    obtain ⟨hp_icc, hpp⟩ := Finset.mem_filter.mp hp_N
    obtain ⟨hp3, hp_hi⟩ := Finset.mem_Icc.mp hp_icc
    rw [hN_eq] at hp_hi
    rcases eq_or_lt_of_le hp_hi with rfl | hlt
    · exact hnot_p (hN_eq ▸ hpp)
    · exact hp_not_m (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp3, Nat.le_of_lt_succ hlt⟩, hpp⟩)
  · apply Finset.eq_empty_iff_forall_notMem.mpr
    intro p hp
    obtain ⟨hp_sdiff, _⟩ := Finset.mem_filter.mp hp
    obtain ⟨hp_m, hp_not_N⟩ := Finset.mem_sdiff.mp hp_sdiff
    obtain ⟨hp_icc, hpp⟩ := Finset.mem_filter.mp hp_m
    obtain ⟨hp3, hp_hi⟩ := Finset.mem_Icc.mp hp_icc
    exact hp_not_N (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp3, hp_hi.trans h_le⟩, hpp⟩)

/-- **`Step253c` Minimal Countercase Predecessor Blocking Identity:** -/
theorem minimalCountercase_predecessor_blocking_identity
    {W_s M_min : ℕ} (_hW : 2 ≤ W_s) (_hM : 4 ≤ M_min)
    (_h_not_prime : ¬ Nat.Prime M_min)
    (L : PeanoFivePopulationLedger W_s (M_min - 1) M_min)
    (h_curr_zero : L.winCurr = ∅) (h_ent_zero : L.entrantWin = ∅) (h_exit_zero : L.exitWin = ∅)
    (h_decomp : L.winCurr.card = L.retainedTwin.card + L.relRough.card + L.relWheel.card + L.entrantWin.card)
    (h_con : L.winCurr.card + L.blkRough.card + L.blkWheel.card + L.exitWin.card =
      L.winPrev.card + L.relRough.card + L.relWheel.card + L.entrantWin.card) :
    L.retainedTwin.card = 0 ∧ L.relRough.card = 0 ∧ L.relWheel.card = 0 ∧
    L.winPrev.card = L.blkRough.card + L.blkWheel.card := by
  have hc0 : L.winCurr.card = 0 := by rw [h_curr_zero, Finset.card_empty]
  have he0 : L.entrantWin.card = 0 := by rw [h_ent_zero, Finset.card_empty]
  have hx0 : L.exitWin.card = 0 := by rw [h_exit_zero, Finset.card_empty]
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- **Uniform 6-Lane Countercase Threshold (`28 ≤ E`, `1 ≤ A_ge7(E)`) & `K09-008` Full Least-Owner / Horizontal State Laws:** -/
theorem uniform_sixLane_countercase_and_k09_008_leastOwner_partition
    {E M : ℕ} (J : Finset ℕ) (hEven : E % 2 = 0) (h4 : 4 ≤ E) (_hM2 : 2 ≤ M)
    (hJ_odd : ∀ p ∈ J, Nat.Prime p ∧ p ≠ 2) :
    let W_M := Finset.range (M - 1)
    let P_M := (Finset.Icc 2 (Topologies.Domains.NaturalNumbers.isqrtExec (2 * M))).filter Nat.Prime
    let obsAt := fun p R => (p ∣ (M - R) ∧ p < M - R) ∨ (p ∣ (M + R) ∧ p < M + R)
    let lpfSlice := fun p => W_M.filter (fun R => p ∈ P_M ∧ obsAt p R ∧ ∀ q ∈ P_M, q < p → ¬ obsAt q R)
    let G_full := (W_M.filter (fun R => ∀ p ∈ P_M, ¬ obsAt p R)).card
    (¬ Nonempty (limits.PrimeToPrimeComplementRelationships.GoldbachPrimePair E) →
      28 ≤ E ∧
      1 ≤ ExactSpecies.SixRail_EvenSpecies.closedFormChordCountGe7 E ∧
      ¬ ((E - 3) ∈ PrimePulseGenerator.FTDMPrimeSourceGenerator.UnifiedPrimeCarrier) ∧
      ¬ ((E - 5) ∈ PrimePulseGenerator.FTDMPrimeSourceGenerator.UnifiedPrimeCarrier)) ∧
    G_full + (∑ p ∈ P_M, (lpfSlice p).card) = M - 1 ∧
    ((∑ p ∈ P_M, (lpfSlice p).card) < M - 1 → 0 < G_full) ∧
    (G_full = 0 ↔ (∑ p ∈ P_M, (lpfSlice p).card) = M - 1) ∧
    (∏ p ∈ J, Operations.OMC.OMCsubgroupDefinitions.pairedRayClassCount p (2 * M)) =
      ∏ p ∈ J, (if p ∣ M then 1 else 2) := by
  intro W_M P_M obsAt lpfSlice G_full
  set W_surv := W_M.filter (fun R => ∀ p ∈ P_M, ¬ obsAt p R)
  have hG_eq : G_full = W_surv.card := rfl
  have hpart : G_full + (∑ p ∈ P_M, (lpfSlice p).card) = M - 1 := by
    rw [hG_eq]
    have hdisj_slices : (↑P_M : Set ℕ).PairwiseDisjoint lpfSlice := by
      intro p1 _ p2 _ hne
      refine Finset.disjoint_left.mpr fun R h1 h2 => ?_
      obtain ⟨_, hp1_in, hobs1, hmin1⟩ := Finset.mem_filter.mp h1
      obtain ⟨_, hp2_in, hobs2, hmin2⟩ := Finset.mem_filter.mp h2
      rcases lt_trichotomy p1 p2 with hlt | heq | hgt
      · exact hmin2 p1 hp1_in hlt hobs1
      · exact hne heq
      · exact hmin1 p2 hp2_in hgt hobs2
    have hdisj_surv : Disjoint W_surv (P_M.biUnion lpfSlice) := by
      refine Finset.disjoint_left.mpr fun R hsurv hbi => ?_
      obtain ⟨p, hp_in, hslice⟩ := Finset.mem_biUnion.mp hbi
      exact (Finset.mem_filter.mp hsurv).2 p hp_in (Finset.mem_filter.mp hslice).2.2.1
    have hunion : W_surv ∪ P_M.biUnion lpfSlice = W_M := by
      ext R
      simp only [W_surv, lpfSlice, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter]
      constructor
      · rintro (⟨hR, _⟩ | ⟨_, _, ⟨hR, _⟩⟩) <;> exact hR
      · intro hR
        by_cases hall : ∀ p ∈ P_M, ¬ obsAt p R
        · exact Or.inl ⟨hR, hall⟩
        · have hne : (P_M.filter (fun p => obsAt p R)).Nonempty := by
            by_contra hemp
            rw [Finset.not_nonempty_iff_eq_empty] at hemp
            exact hall fun p hp hobs =>
              Finset.notMem_empty p (hemp ▸ Finset.mem_filter.mpr ⟨hp, hobs⟩)
          set p0 := (P_M.filter (fun p => obsAt p R)).min' hne
          obtain ⟨hp0_in, hobs0⟩ := Finset.mem_filter.mp (Finset.min'_mem _ hne)
          refine Or.inr ⟨p0, hp0_in, hR, hp0_in, hobs0, fun q hq hlt hq_obs => ?_⟩
          have hle : p0 ≤ q :=
            Finset.min'_le (P_M.filter (fun p => obsAt p R)) q (Finset.mem_filter.mpr ⟨hq, hq_obs⟩)
          linarith
    rw [← Finset.card_biUnion hdisj_slices, ← Finset.card_union_of_disjoint hdisj_surv,
      hunion, Finset.card_range]
  refine ⟨?_, hpart, fun hlt => by linarith, ⟨fun h0 => by linarith, fun heq => by linarith⟩, ?_⟩
  · intro h_no
    have h28 : 28 ≤ E := by
      by_contra hlt28
      have hle27 : E ≤ 27 := by linarith
      have hle26 : E ≤ 26 := by
        rcases eq_or_lt_of_le hle27 with rfl | hlt27
        · norm_num at hEven
        · linarith
      obtain ⟨p₁, p₂, _, hp1, hp2, hle, hsum⟩ :=
        ValidGoldbachEvenRules.lower_prime_prefix_closes_four_through_twentysix hEven h4 hle26
      exact h_no ⟨{ p₁ := p₁, p₂ := p₂, hp₁ := hp1, hp₂ := hp2, h_le := hle, h_sum := hsum }⟩
    have hchord_pos :=
      (ExactSpecies.SixRail_EvenSpecies.closedFormChordCountGe7_pos_and_threeven_doubling
        (k := 2) hEven h28 le_rfl).1
    refine ⟨h28, hchord_pos, ?_, ?_⟩
    · intro hp3
      have hsub : E - 3 + 3 = E := Nat.sub_add_cancel (by linarith)
      exact h_no ⟨{
        p₁ := 3, p₂ := E - 3, hp₁ := Nat.prime_three, hp₂ := hp3,
        h_le := by linarith, h_sum := by linarith }⟩
    · intro hp5
      have hsub : E - 5 + 5 = E := Nat.sub_add_cancel (by linarith)
      have hp_five : Nat.Prime 5 := by norm_num
      exact h_no ⟨{
        p₁ := 5, p₂ := E - 5, hp₁ := hp_five, hp₂ := hp5,
        h_le := by linarith, h_sum := by linarith }⟩
  · refine Finset.prod_congr rfl fun p hpJ => ?_
    obtain ⟨hp_pr, hp_ne2⟩ := hJ_odd p hpJ
    unfold Operations.OMC.OMCsubgroupDefinitions.pairedRayClassCount
    have hdvd_iff : p ∣ 2 * M ↔ p ∣ M := by
      constructor
      · intro hd
        exact (hp_pr.dvd_mul.mp hd).resolve_left fun hp2 =>
          hp_ne2 ((Nat.prime_dvd_prime_iff_eq hp_pr Nat.prime_two).mp hp2)
      · exact fun hd => dvd_mul_of_dvd_right hd 2
    by_cases h : p ∣ M
    · rw [ite_eq_left (hdvd_iff.mpr h), ite_eq_left h]
    · rw [ite_eq_right (mt hdvd_iff.mp h), ite_eq_right h]

end
end ExactFlickerTheorem.Goldbach.CountercaseGoldbachRules
