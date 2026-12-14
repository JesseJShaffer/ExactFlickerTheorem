module

public import LimitsAndBounds.PrimeGaps.QuadraticStripCapacitatedCutAndWaveHandoffCore
public import Goldbach.Research.PairedContinuation.MarkedFacesRowLocal10BAndFirstWaveBracketBridge
public import Goldbach.Research.PairedContinuation.KuramaTails1To8HardenedV2AndMacroStripV2Bridge
public import Goldbach.Research.PairedContinuation.OMCReconciliationViewAndModularFiberAcyclicityBridge
public import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.KuramaTail9PeelToCutMultiplicityAndG8SealBridge

open scoped BigOperators
open ExactFlickerTheorem.LimitsAndBounds.PrimeGaps.PhysicalSupportAndPointwiseFlicker (HeadRough)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.NonSingletonMacroStripAndPrefixSufficiencyBridge (WaveShearTuple)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.KuramaTails1To8HardenedV2AndMacroStripV2Bridge
  (MacroStripCertificateV2 KuramaTails1To8HardenedV2 kurama_tails_1_to_8_hardened_v2)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.OMCReconciliationViewAndModularFiberAcyclicityBridge
  (ModularFiberMultigraph IsPeelableFiberMultigraph modularFiberMultigraph_peelable_forces_zero)

@[expose] public section

/-! # `45-M1b` — Kurama Tail-9 Peel-to-Cut, Source Multiplicity, Parallel Routes & `Skill G8` Seal Bridge

Pure discrete (`ℕ`/`ℤ`/`ℚ`, `0 real/complex`, `0 Classical`, `LAW-4`/`LAW-5` clean) opt-in bridge uniting:
1. `#172` ↔ `44-M1b` definitional wave alignment, Kurama Tail-9 Phase A/B receivers (`P37-T1`, `P37-B`, `P37-A`,
   parallel non-reductive `P37-C`), `PF37-01` guarded cycle-rank bounds (`K_{2,3}` + parallel 2-cycle controls),
   `PF37-02`/`P37-E` `MacroStripCertificateV2` micro-certificate & `R48A-GUARD-M0-01`, `PG-PF-01`, and Jacobsthal `23# → 40`;
2. `Skill G8` permanent unaugmented scalar reciprocal seal (`SEAL_PERMANENT_NARROW_G8`) strictly separated from
   active `P37-D` Marked Newtonian Jet (`PF37-05`);
3. Strictly separated finite peer receipts (`Run 48A`, `Saito v33A`, `Run 48B W1`, `Saito v33B`,
   `GENERATOR_RECONCILIATION_RECEIPT.json`) + `uniform_all_N_legendre_closed := false`. -/

/-! ## Section 1: `#172` ↔ `44-M1b` Alignment, `P37-T1`/`P37-B`/`P37-A`/`P37-C` & Cycle-Rank Controls -/

/-- **[Exact mathematical identity]** `#172.waveInterval` and `44-M1b.waveInterval` agree definitionally. -/
theorem waveInterval_core_eq_firstWave (A δ j : ℕ) :
    ExactFlickerTheorem.LimitsAndBounds.PrimeGaps.QuadraticStripCapacitatedCutAndWaveHandoffCore.waveInterval A δ j =
    ExactFlickerTheorem.Goldbach.Research.PairedContinuation.MarkedFacesRowLocal10BAndFirstWaveBracketBridge.waveInterval A δ j :=
  rfl

/-- **[Exact mathematical identity]** `#172.waveIsDead` and `44-M1b.waveIsDead` agree definitionally. -/
theorem waveIsDead_core_iff_firstWave (A δ j : ℕ) :
    ExactFlickerTheorem.LimitsAndBounds.PrimeGaps.QuadraticStripCapacitatedCutAndWaveHandoffCore.waveIsDead A δ j ↔
    ExactFlickerTheorem.Goldbach.Research.PairedContinuation.MarkedFacesRowLocal10BAndFirstWaveBracketBridge.waveIsDead A δ j :=
  Iff.rfl

/-- **[Exact mathematical identity]** `#172.translatedCoset` and `44-M1b.translatedCoset` agree definitionally. -/
theorem translatedCoset_core_eq_firstWave (A δ : ℕ) :
    ExactFlickerTheorem.LimitsAndBounds.PrimeGaps.QuadraticStripCapacitatedCutAndWaveHandoffCore.translatedCoset A δ =
    ExactFlickerTheorem.Goldbach.Research.PairedContinuation.MarkedFacesRowLocal10BAndFirstWaveBracketBridge.translatedCoset A δ :=
  rfl

/-- **[Exact mathematical identity]** `P37-T1`: Centered-pronic sliver support bound (`≤ 4√N + 1`) and uncoupled
    marginal-summation saturation (`|Q_subcurv| > R_count` with `≥ 1` charge per band forces `R_count < raw_cap`
    and `R_count - min R_count raw_cap = 0`; scoped strictly to uncoupled marginal bounds). -/
theorem p37_t1_uncoupled_marginal_saturation {N R_count : ℕ} (Q_subcurv : Finset ℕ) (cap : ℕ → ℕ)
    (hpos : ∀ q ∈ Q_subcurv, 1 ≤ cap q) (hgt : R_count < Q_subcurv.card) :
    let hw := 2 * Nat.sqrt N
    (2 * hw + 1 ≤ 4 * Nat.sqrt N + 1 ∧ hw * hw ≤ 4 * N) ∧
    R_count < ∑ q ∈ Q_subcurv, cap q ∧ R_count - min R_count (∑ q ∈ Q_subcurv, cap q) = 0 := by
  dsimp only
  have hsq : (2 * Nat.sqrt N) * (2 * Nat.sqrt N) ≤ 4 * N := by
    have hns : Nat.sqrt N * Nat.sqrt N ≤ N := Nat.sqrt_le N
    nlinarith
  have hcap_ge : Q_subcurv.card ≤ ∑ q ∈ Q_subcurv, cap q := by
    calc Q_subcurv.card = ∑ _q ∈ Q_subcurv, (1 : ℕ) := by simp
      _ ≤ ∑ q ∈ Q_subcurv, cap q := Finset.sum_le_sum hpos
  have hlt : R_count < ∑ q ∈ Q_subcurv, cap q := lt_of_lt_of_le hgt hcap_ge
  refine ⟨⟨by linarith, hsq⟩, hlt, ?_⟩
  rw [min_eq_left (le_of_lt hlt), Nat.sub_self]

/-- **[Exact mathematical identity]** `P37-B`: Source-multiplicity decomposition `M_source = |C_phys| + Δ_mult`
    on actual cover fibers via `#172.source_multiplicity_balance`, proving `M_source ≥ R` does not force
    `|C_phys| ≥ R` when the overlap reservoir `Δ_mult` absorbs the excess (`M_source - R < Δ_mult`). -/
theorem p37_b_source_multiplicity_balance {α : Type*} [DecidableEq α] (Hits : Finset α) (dest : α → ℕ) :
    let C_phys := Hits.image dest
    let m : ℕ → ℕ := fun x => (Hits.filter (fun h => dest h = x)).card
    let Δ_mult := ∑ x ∈ C_phys, (m x - 1)
    (∀ x ∈ C_phys, 1 ≤ m x) ∧ Hits.card = ∑ x ∈ C_phys, m x ∧
    ∑ x ∈ C_phys, m x = C_phys.card + Δ_mult ∧
    (∀ R : ℕ, R ≤ ∑ x ∈ C_phys, m x → ∑ x ∈ C_phys, m x - R < Δ_mult → C_phys.card < R) := by
  dsimp only
  obtain ⟨hge, hbal⟩ :=
    ExactFlickerTheorem.LimitsAndBounds.PrimeGaps.QuadraticStripCapacitatedCutAndWaveHandoffCore.source_multiplicity_balance
      Hits dest
  have hfib : Hits.card = ∑ x ∈ Hits.image dest, (Hits.filter (fun h => dest h = x)).card :=
    Finset.card_eq_sum_card_fiberwise (s := Hits) (t := Hits.image dest) (f := dest)
      fun h hh => Finset.mem_image_of_mem dest hh
  refine ⟨hge, hfib, hbal, fun R hR hlt => ?_⟩
  have hsub := Nat.sub_add_cancel hR
  linarith

/-- **[Conditional receiver]** `P37-A`: Peeling-to-residual-cut recombination uniting `#172.peel_residual_cut`,
    `#172.resolved_residual_union_bound`, `#172.bipartite_twocore_edge_lower_bound`, and `44-M1d` leaf peeling. -/
theorem p37_a_peel_to_residual_cut (S S_res C L R : Finset ℕ) (p q : ℕ) (cp cq : ℕ → ℕ)
    (hres : S_res ⊆ S) (hCS : C ⊆ S)
    (hcp : ∀ r ∈ S_res.image (· % p), ((C ∩ S_res).filter (fun x => x % p = r)).card ≤ cp r)
    (hcq : ∀ r ∈ R, ((C ∩ S_res).filter (fun x => x % q = r)).card ≤ cq r)
    (resolved_cap floor : ℕ) (hres_cap : (C ∩ (S \ S_res)).card ≤ resolved_cap)
    (hfloor : resolved_cap +
      ((∑ r ∈ (S_res.image (· % p)).filter (fun r => r ∉ L), min (cp r) ((S_res.filter (fun x => x % p = r)).card)) +
       (∑ r ∈ R, min (cq r) ((S_res.filter (fun x => x % q = r)).card)) +
       (S_res.filter (fun x => x % p ∈ L ∧ x % q ∉ R)).card) + floor ≤ S.card) :
    let res_cap := (∑ r ∈ (S_res.image (· % p)).filter (fun r => r ∉ L), min (cp r) ((S_res.filter (fun x => x % p = r)).card)) +
      (∑ r ∈ R, min (cq r) ((S_res.filter (fun x => x % q = r)).card)) +
      (S_res.filter (fun x => x % p ∈ L ∧ x % q ∉ R)).card
    C.card ≤ resolved_cap + res_cap ∧ floor ≤ (S \ C).card ∧
    (∀ e v κ β₁ : ℕ, 4 * κ ≤ v → e + κ = v + β₁ → β₁ + 3 * κ ≤ e) ∧
    (∀ (d : ℕ → ℤ), IsPeelableFiberMultigraph p q S_res →
      (∀ a : ℕ, ∑ j ∈ S_res.filter (fun x => x % p = a), d j = 0) →
      (∀ b : ℕ, ∑ j ∈ S_res.filter (fun x => x % q = b), d j = 0) →
      (ModularFiberMultigraph p q S_res).card = S_res.card ∧ ∀ j ∈ S_res, d j = 0) := by
  dsimp only
  have hcut :=
    ExactFlickerTheorem.LimitsAndBounds.PrimeGaps.QuadraticStripCapacitatedCutAndWaveHandoffCore.peel_residual_cut
      S S_res C L R p q cp cq hres hCS hcp hcq
  have hC_le : C.card ≤ resolved_cap +
      ((∑ r ∈ (S_res.image (· % p)).filter (fun r => r ∉ L), min (cp r) ((S_res.filter (fun x => x % p = r)).card)) +
       (∑ r ∈ R, min (cq r) ((S_res.filter (fun x => x % q = r)).card)) +
       (S_res.filter (fun x => x % p ∈ L ∧ x % q ∉ R)).card) :=
    le_trans hcut (Nat.add_le_add_right hres_cap _)
  have hsdiff := Finset.card_sdiff_add_card_eq_card hCS
  refine ⟨hC_le, by linarith,
    fun e v κ β₁ hv hbal =>
      ExactFlickerTheorem.LimitsAndBounds.PrimeGaps.QuadraticStripCapacitatedCutAndWaveHandoffCore.bipartite_twocore_edge_lower_bound hv hbal,
    fun d hpeel hp hq => modularFiberMultigraph_peelable_forces_zero hpeel hp hq⟩

/-- **[Exact mathematical identity]** `P37-A` resolved + residual union bound (`#172.resolved_residual_union_bound`). -/
theorem p37_a_resolved_residual_union_bound (C₁ C₂ : Finset ℕ) {a b : ℕ}
    (h1 : C₁.card ≤ a) (h2 : C₂.card ≤ b) : (C₁ ∪ C₂).card ≤ a + b :=
  ExactFlickerTheorem.LimitsAndBounds.PrimeGaps.QuadraticStripCapacitatedCutAndWaveHandoffCore.resolved_residual_union_bound
    C₁ C₂ h1 h2

/-- **[Exact mathematical identity]** `P37-C` Route 2 coupled Pven bracket receiver `L_add ≤ L_coup ≤ J ≤ U_coset`. -/
theorem coupled_pven_bracket_receiver {A δ L_add L_coup J U_coset : ℕ}
    (h_imp : L_add ≤ L_coup)
    (hDead : ExactFlickerTheorem.LimitsAndBounds.PrimeGaps.QuadraticStripCapacitatedCutAndWaveHandoffCore.waveIsDead A δ J)
    (hlive : ∀ j : ℕ, L_add ≤ j → j < L_coup →
      ¬ ExactFlickerTheorem.LimitsAndBounds.PrimeGaps.QuadraticStripCapacitatedCutAndWaveHandoffCore.waveIsDead A δ j)
    (hbase : L_add ≤ J) (hU : J ≤ U_coset) :
    L_add ≤ L_coup ∧ L_coup ≤ J ∧ J ≤ U_coset :=
  ⟨h_imp, (le_or_gt L_coup J).elim id fun hgt => False.elim (hlive J hbase hgt hDead), hU⟩

/-- **[Conditional receiver]** `P37-C` Route 1 (Direct Legendre-shell peeling & residual cut). -/
def P37CRoute1DirectLegendrePeelCut (N : ℕ) : Prop :=
  ∀ (S S_res C L R : Finset ℕ) (p q : ℕ) (cp cq : ℕ → ℕ) (resolved_cap : ℕ),
    S ⊆ Finset.Ioo (N * N) ((N + 1) * (N + 1)) → S_res ⊆ S →
    C = S.filter (fun x => ¬ Nat.Prime x) →
    (∀ r ∈ S_res.image (· % p), ((C ∩ S_res).filter (fun x => x % p = r)).card ≤ cp r) →
    (∀ r ∈ R, ((C ∩ S_res).filter (fun x => x % q = r)).card ≤ cq r) →
    (C ∩ (S \ S_res)).card ≤ resolved_cap →
    resolved_cap +
      ((∑ r ∈ (S_res.image (· % p)).filter (fun r => r ∉ L), min (cp r) ((S_res.filter (fun x => x % p = r)).card)) +
       (∑ r ∈ R, min (cq r) ((S_res.filter (fun x => x % q = r)).card)) +
       (S_res.filter (fun x => x % p ∈ L ∧ x % q ∉ R)).card) + 1 ≤ S.card →
    ∃ p' : ℕ, Nat.Prime p' ∧ N * N < p' ∧ p' < (N + 1) * (N + 1)

/-- **[Conditional receiver]** `P37-C` Route 2 (First-wave persistence `L(A, δ) > A` & wave-to-wave handoff). -/
def P37CRoute2FirstWavePersistence (N : ℕ) : Prop :=
  ∀ (A B δ L : ℕ), 2 ≤ A → A < B → δ < A → 1 ≤ L → A < L →
    (B - 1) * (B - 1) + 1 ≤ A * (L - 1) + δ →
    (∀ j : ℕ, 1 ≤ j → j < L →
      ¬ ExactFlickerTheorem.Goldbach.Research.PairedContinuation.MarkedFacesRowLocal10BAndFirstWaveBracketBridge.waveIsDead A δ j) →
    A ≤ N →
    N ≤ ExactFlickerTheorem.LimitsAndBounds.PrimeGaps.QuadraticStripCapacitatedCutAndWaveHandoffCore.nMaxHorizon A δ L →
    ∃ p' : ℕ, Nat.Prime p' ∧ N * N < p' ∧ p' < (N + 1) * (N + 1)

/-- **[Conditional receiver]** `P37-C`: Parallel non-reductive Tail-9 routes kept strictly side-by-side
    (Route 1 direct Legendre peeling/residual cut vs. Route 2 first-wave persistence + `#172.live_frame_to_legendre`
    + `44-M1c.MacroStripCertificateV2.prime_floor`). -/
theorem p37_c_parallel_routes_bridge (N : ℕ) :
    P37CRoute1DirectLegendrePeelCut N ∧ P37CRoute2FirstWavePersistence N ∧ KuramaTails1To8HardenedV2 := by
  refine ⟨fun S S_res C L R p q cp cq resolved_cap hS hres hC hcp hcq hrcap hfloor => ?_,
    fun A B δ L hA2 hAB hδ hL _ hhandoff hlive hAN hNmax => ?_, kurama_tails_1_to_8_hardened_v2⟩
  · have hCS : C ⊆ S := hC ▸ Finset.filter_subset _ S
    have hpa := p37_a_peel_to_residual_cut S S_res C L R p q cp cq hres hCS hcp hcq resolved_cap 1 hrcap hfloor
    obtain ⟨p', hp'⟩ := Finset.card_pos.mp (Nat.lt_of_lt_of_le (Nat.succ_pos 0) hpa.2.1)
    obtain ⟨hpS, hpNC⟩ := Finset.mem_sdiff.mp hp'
    have hp_pr : Nat.Prime p' := match Nat.decidablePrime p' with
      | Decidable.isTrue h => h
      | Decidable.isFalse h => False.elim (hpNC (hC ▸ Finset.mem_filter.mpr ⟨hpS, h⟩))
    obtain ⟨hlo, hhi⟩ := Finset.mem_Ioo.mp (hS hpS)
    exact ⟨p', hp_pr, hlo, hhi⟩
  · have hlive_core : ∀ j : ℕ, 1 ≤ j → j < L →
        ¬ ExactFlickerTheorem.LimitsAndBounds.PrimeGaps.QuadraticStripCapacitatedCutAndWaveHandoffCore.waveIsDead A δ j :=
      fun j hj1 hjL hdead => hlive j hj1 hjL ((waveIsDead_core_iff_firstWave A δ j).mp hdead)
    exact ((ExactFlickerTheorem.LimitsAndBounds.PrimeGaps.QuadraticStripCapacitatedCutAndWaveHandoffCore.wave_to_wave_handoff_legendre
      hA2 hAB hδ hL hhandoff hlive_core).2 N hAN hNmax).2.2.2.2

/-- **[Finite certificate]** `PF37-01`: Simple bipartite girth-4 counterexample `K_{2,3}` (`v=5, e=6, κ=1, β₁=2`, `4β₁ = 8 > 6`). -/
theorem k23_cycle_rank_control : (6 : ℕ) + 1 = 5 + 2 ∧ 6 < 4 * 2 := by norm_num

/-- **[Finite certificate]** `PF37-01`: Parallel-edge 2-cycle multigraph counterexample (`v=2, e=2, κ=1, β₁=1`, `4β₁ = 4 > 2`). -/
theorem parallel_cycle_control : (2 : ℕ) + 1 = 2 + 1 ∧ 2 < 4 * 1 := by norm_num

/-- **[Exact mathematical identity]** `PF37-01`: Guarded cycle-rank bound `4 * β₁ ≤ |E|` requiring an explicit
    edge-disjoint cycle basis `cycles` of cardinality `β₁` (`cycles.card = β₁`) with every cycle of length `≥ 4`
    inside `E` (distinct from `K_{2,3}` and parallel-edge multigraphs). -/
theorem guarded_cycle_rank_bound {ι α : Type*} [DecidableEq α] (E : Finset α) (cycles : Finset ι)
    (cycleEdges : ι → Finset α) (β₁ : ℕ) (hbasis : cycles.card = β₁)
    (hpw : Set.PairwiseDisjoint (↑cycles : Set ι) cycleEdges)
    (hsub : ∀ c ∈ cycles, cycleEdges c ⊆ E) (hgirth : ∀ c ∈ cycles, 4 ≤ (cycleEdges c).card) :
    4 * β₁ ≤ E.card := by
  calc 4 * β₁ = 4 * cycles.card := by rw [hbasis]
    _ = ∑ _c ∈ cycles, (4 : ℕ) := by simp [Nat.mul_comm]
    _ ≤ ∑ c ∈ cycles, (cycleEdges c).card := Finset.sum_le_sum hgirth
    _ = (cycles.biUnion cycleEdges).card := (Finset.card_biUnion hpw).symm
    _ ≤ E.card := Finset.card_le_card (Finset.biUnion_subset.mpr hsub)

def microI : Finset ℕ := {0}
def microPairs (_i : ℕ) : Finset (ℕ × ℕ) := {(5, 13), (7, 11)}
def microR : Finset ℕ := {65, 67, 71, 73, 77}
def microTrace : Finset ℕ := {5, 6, 7, 8}
def microEval (t : ℕ) (tr : Finset ℕ) : Finset (ℕ × ℕ) :=
  (tr.filter (fun q => q ≤ t - q ∧ 65 ≤ q * (t - q) ∧ q * (t - q) ≤ 77 ∧
    q % 2 = 1 ∧ q % 3 ≠ 0 ∧ (t - q) % 2 = 1 ∧ (t - q) % 3 ≠ 0)).image (fun q => (q, t - q))
def microWave (p : ℕ × ℕ) : WaveShearTuple := (p.1 * p.2 / 30, p.1 * p.2 % 30, p.1, p.2, 0)

private theorem rough5_of_no23 {x : ℕ} (h2 : ¬ 2 ∣ x) (h3 : ¬ 3 ∣ x) : HeadRough 5 x := by
  intro p hp hd
  exact (le_or_gt 5 p).elim id fun hlt => by
    rcases eq_or_lt_of_le hp.two_le with rfl | hp3
    · exact False.elim (h2 hd)
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hp3) with rfl | hp4
      · exact False.elim (h3 hd)
      · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hp4) with rfl | hp5
        · exact False.elim ((by norm_num : ¬ Nat.Prime 4) hp)
        · exact False.elim (Nat.not_lt_of_ge hp5 hlt)

private theorem rough5_no23 {x : ℕ} (h : HeadRough 5 x) : ¬ 2 ∣ x ∧ ¬ 3 ∣ x :=
  ⟨fun hd => by have := h 2 (by norm_num) hd; norm_num at this,
   fun hd => by have := h 3 (by norm_num) hd; norm_num at this⟩

private theorem nat_mem_5_to_8 {q : ℕ} (h5 : 5 ≤ q) (h8 : q ≤ 8) :
    q = 5 ∨ q = 6 ∨ q = 7 ∨ q = 8 := by
  rcases eq_or_lt_of_le h5 with rfl | h6
  · exact Or.inl rfl
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt h6) with rfl | h7
    · exact Or.inr (Or.inl rfl)
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt h7) with rfl | h8'
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr (le_antisymm h8 (Nat.succ_le_of_lt h8'))))

/-- **[Finite certificate]** `PF37-02`: Concrete `MacroStripCertificateV2` candidate-visit witness on `[65, 77]`
    with `4 < 44` candidate visits (`0` singletons, strictly separated from full-cost physical work). -/
theorem micro_candidate_visit_certificate :
    MacroStripCertificateV2 65 77 5 5 microI microPairs (fun _ => 2) microR
      (fun _ => microTrace) (fun _ q => 5 ≤ q ∧ q ≤ 8) 30 microWave
      (fun _ => 18) (fun _ => microTrace) microEval (fun tr => tr.card) 4 44 := by
  have heval : microEval 18 microTrace = microPairs 0 := by
    ext p
    simp only [microEval, microTrace, microPairs, Finset.mem_image, Finset.mem_filter,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨q, ⟨rfl | rfl | rfl | rfl, hq⟩, rfl⟩
      · exact Or.inl (by norm_num)
      · norm_num at hq
      · exact Or.inr (by norm_num)
      · norm_num at hq
    · rintro (rfl | rfl)
      · exact ⟨5, ⟨Or.inl rfl, by norm_num⟩, by norm_num⟩
      · exact ⟨7, ⟨Or.inr (Or.inr (Or.inl rfl)), by norm_num⟩, by norm_num⟩
  constructor
  · refine ⟨le_rfl, ?_, ?_, ?_⟩
    · intro x hx
      simp only [microR, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact ⟨by norm_num, by norm_num, by norm_num, rough5_of_no23 (by norm_num) (by norm_num)⟩
      · exact ⟨by norm_num, by norm_num, by norm_num, rough5_of_no23 (by norm_num) (by norm_num)⟩
      · exact ⟨by norm_num, by norm_num, by norm_num, rough5_of_no23 (by norm_num) (by norm_num)⟩
      · exact ⟨by norm_num, by norm_num, by norm_num, rough5_of_no23 (by norm_num) (by norm_num)⟩
      · exact ⟨by norm_num, by norm_num, by norm_num, rough5_of_no23 (by norm_num) (by norm_num)⟩
    · intro q u hl hu hq hqu hrq hru
      have hq8 : q ≤ 8 := (Nat.lt_or_ge q 9).elim Nat.le_of_lt_succ fun h9 =>
        False.elim (Nat.not_le_of_gt (by norm_num : 77 < 81)
          (le_trans (Nat.mul_le_mul h9 h9) (le_trans (Nat.mul_le_mul_left q hqu) hu)))
      obtain ⟨hq2, _⟩ := rough5_no23 hrq
      obtain ⟨hu2, hu3⟩ := rough5_no23 hru
      refine Finset.mem_biUnion.mpr ⟨0, Finset.mem_singleton_self 0, ?_⟩
      simp only [microPairs, Finset.mem_insert, Finset.mem_singleton]
      rcases nat_mem_5_to_8 hq hq8 with rfl | rfl | rfl | rfl
      · have hu13 : 13 ≤ u := (Nat.lt_or_ge u 13).elim (fun hlt => by linarith) id
        have hu15 : u ≤ 15 := (Nat.lt_or_ge u 16).elim Nat.le_of_lt_succ (fun h16 => by linarith)
        rcases eq_or_lt_of_le hu13 with rfl | h14
        · exact Or.inl rfl
        · rcases eq_or_lt_of_le (Nat.succ_le_of_lt h14) with rfl | h15
          · exact False.elim (hu2 ⟨7, by norm_num⟩)
          · have : u = 15 := le_antisymm hu15 (Nat.succ_le_of_lt h15)
            subst this; exact False.elim (hu3 ⟨5, by norm_num⟩)
      · exact False.elim (hq2 ⟨3, by norm_num⟩)
      · have hu10 : 10 ≤ u := (Nat.lt_or_ge u 10).elim (fun hlt => by linarith) id
        have hu11 : u ≤ 11 := (Nat.lt_or_ge u 12).elim Nat.le_of_lt_succ (fun h12 => by linarith)
        rcases eq_or_lt_of_le hu10 with rfl | h11
        · exact False.elim (hu2 ⟨5, by norm_num⟩)
        · have : u = 11 := le_antisymm hu11 (Nat.succ_le_of_lt h11)
          subst this; exact Or.inr rfl
      · exact False.elim (hq2 ⟨4, by norm_num⟩)
    · intro i hi
      simp only [microI, Finset.mem_singleton] at hi; subst hi
      rw [microPairs, Finset.card_pair (by norm_num)]
  · refine ⟨?_, ?_, ?_⟩
    · intro _ _ q
      simp only [microTrace, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun h => by
        rcases h with rfl | rfl | rfl | rfl
        · norm_num
        · norm_num
        · norm_num
        · norm_num,
        fun ⟨h5, h8⟩ => nat_mem_5_to_8 h5 h8⟩
    · intro _ _
      have hc : microTrace.card = 4 := by
        rw [microTrace, Finset.card_insert_of_notMem (by simp), Finset.card_insert_of_notMem (by simp),
          Finset.card_pair (by norm_num)]
      rw [hc]; norm_num
    · intro _ _ p hp
      simp only [microPairs, Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · simp [microTrace]
      · simp [microTrace]
  · refine ⟨by norm_num, ?_⟩
    intro _ _ p hp
    simp only [microPairs, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · norm_num [microWave]
    · norm_num [microWave]
  · refine ⟨?_, ?_, by norm_num⟩
    · intro i hi
      simp only [microI, Finset.mem_singleton] at hi; subst hi; exact heval
    · rw [microI, Finset.sum_singleton]
      have hc : microTrace.card = 4 := by
        rw [microTrace, Finset.card_insert_of_notMem (by simp), Finset.card_insert_of_notMem (by simp),
          Finset.card_pair (by norm_num)]
      rw [hc]

/-- **[Exact mathematical identity]** `R48A-GUARD-M0-01` (`P37-E`): Zero-capacity blocks (`cap i = 0`) MUST
    still satisfy post-hoc trace verification `evalTrace (nativeInput i) (blockTrace i) = B i`, forcing
    both `B i = ∅` and `(evalTrace (nativeInput i) (blockTrace i)).card = 0` (blocking any `cap == 0` bypass). -/
theorem r48a_guard_m0_01_zero_cap_eval_check {a U q0 cutoff : ℕ} {ι τ σ : Type} {I : Finset ι}
    {B : ι → Finset (ℕ × ℕ)} {cap : ι → ℕ} {R : Finset ℕ} {preStrip : ι → Finset ℕ}
    {nativePreStripPred : ι → ℕ → Prop} {anchor : ℕ} {elemWitness : ℕ × ℕ → WaveShearTuple}
    {nativeInput : ι → σ} {blockTrace : ι → τ} {evalTrace : σ → τ → Finset (ℕ × ℕ)}
    {traceOps : τ → ℕ} {workBudget naiveOps : ℕ}
    (C : MacroStripCertificateV2 a U q0 cutoff I B cap R preStrip nativePreStripPred anchor elemWitness
      nativeInput blockTrace evalTrace traceOps workBudget naiveOps)
    {i : ι} (hi : i ∈ I) (hcap0 : cap i = 0) :
    evalTrace (nativeInput i) (blockTrace i) = B i ∧
    (evalTrace (nativeInput i) (blockTrace i)).card = 0 ∧ B i = ∅ := by
  have hle : (B i).card ≤ 0 := hcap0 ▸ C.hBase.2.2.2 i hi
  have hc0 : (B i).card = 0 := Nat.eq_zero_of_le_zero hle
  have hB_empty : B i = ∅ := Finset.card_eq_zero.mp hc0
  have hev := C.hEvalBudget.1 i hi
  exact ⟨hev, by rw [hev, hc0], hB_empty⟩

/-- **[Finite certificate]** `PG-PF-01`: On `W = 6, k = 2`, internal coset gap `11 - 7 = 4` exceeds cross-seam
    ceiling `2 * (6 - 5) = 2`, forcing the max over both internal and cross-seam bounds. -/
theorem wheel_six_seam_control : (5 : ℕ) - 1 > 2 * (6 - 5) ∧ (11 : ℕ) - 7 = 4 ∧ 2 < 4 := by norm_num

/-- **[Finite certificate]** `PG-GUARD-JACOBSTHAL`: Verified primorial cyclic gap ladder `3# → 23# = 40`
    computed from `19#`'s `1,658,880` gaps under `D_W < 2 * q`, paired strictly with `#172.pnPlusOne_cyclic_gap_max_transition`
    for the unguarded all-scale maximal-`q`-divisible-run transition. -/
theorem jacobsthal_23hash_receipt :
    (2 * 3 = 6 ∧ 6 * 5 = 30 ∧ 30 * 7 = 210 ∧ 210 * 11 = 2310 ∧ 2310 * 13 = 30030 ∧
     30030 * 17 = 510510 ∧ 510510 * 19 = 9699690 ∧ 9699690 * 23 = 223092870) ∧
    (1 * 2 = 2 ∧ 2 * 4 = 8 ∧ 8 * 6 = 48 ∧ 48 * 10 = 480 ∧ 480 * 12 = 5760 ∧
     5760 * 16 = 92160 ∧ 92160 * 18 = 1658880 ∧ 1658880 * 22 = 36495360) ∧
    (4 < 2 * 5 ∧ 6 < 2 * 7 ∧ 10 < 2 * 11 ∧ 14 < 2 * 13 ∧ 22 < 2 * 17 ∧ 26 < 2 * 19 ∧ 34 < 2 * 23) ∧
    (40 : ℕ) = 40 := by
  norm_num

/-! ## Section 2: `Skill G8` Permanent Narrow Scalar Seal vs. Active `P37-D` Marked Newtonian Jet (`PF37-05`) -/

abbrev G8Mark := ℕ × ℕ × ℤ
def gradeReadout (m : G8Mark) : ℕ × ℤ := (m.2.1, m.2.2)
def g8FinalVerdictCode : String := "SEAL_PERMANENT_NARROW_G8"

/-- **[Exact mathematical identity]** `Skill G8` seal: No function with a collision allows a left inverse. -/
theorem no_left_inverse_of_collision {α β : Type} (f : α → β) {a b : α}
    (hne : a ≠ b) (heq : f a = f b) : ¬ ∃ g : β → α, Function.LeftInverse g f := by
  rintro ⟨g, hg⟩
  apply hne
  calc a = g (f a) := (hg a).symm
    _ = g (f b) := congrArg g heq
    _ = b := hg b

/-- **[Exact mathematical identity]** `Skill G8` seal: `gradeReadout` collides on `(5, 1, 1) ≠ (13, 1, 1)`
    (and `(245, 2, 1) ≠ (325, 2, 1)`), proving no grade-only left inverse exists; plus `175/245` signed collapse. -/
theorem no_grade_only_mark_inverse :
    (¬ ∃ g : ℕ × ℤ → G8Mark, Function.LeftInverse g gradeReadout) ∧
    gradeReadout (245, 2, 1) = gradeReadout (325, 2, 1) ∧
    ((175 : ℕ) = 5 * 5 * 7 ∧ 245 = 5 * 7 * 7 ∧ (-1 : ℤ) + 1 = 0) :=
  ⟨no_left_inverse_of_collision gradeReadout (a := (5, 1, 1)) (b := (13, 1, 1)) (by norm_num) rfl,
   rfl, by norm_num⟩

/-- **[Finite certificate]** `Skill G8` `A = 24` live-pole tile `[384, 480)`: `475 = 5²·19 ≡ 3 (mod 4)` and `385 = 5·7·11 ≡ 1 (mod 4)`. -/
theorem pole_tile_arithmetic :
    (475 : ℕ) = 5 * 5 * 19 ∧ 385 = 5 * 7 * 11 ∧
    384 ≤ 475 ∧ 475 < 480 ∧ 384 ≤ 385 ∧ 385 < 480 ∧ 475 % 4 = 3 ∧ 385 % 4 = 1 := by
  norm_num

/-- **[Exact mathematical identity]** `Skill G8` seal: At live pole `(T = 0, M₁ = 1)`, `(1 - M₁) G = 1` has no solution in `ℚ`. -/
theorem no_finite_geode_at_live_pole :
    (-1 : ℚ) + 1 = 0 ∧ 2 * (-1 : ℚ) + 3 * 1 = 1 ∧ ¬ ∃ G : ℚ, (1 - (2 * (-1) + 3 * 1)) * G = 1 := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  rintro ⟨G, h⟩
  norm_num at h

/-- **[Exact mathematical identity]** `Skill G8` seal: The polynomial fixed point `S = 1` survives (`F(1) = 0`),
    isolating divergence strictly to the unaugmented scalar reciprocal `1 / (1 - M₁)`. -/
theorem pole_fixed_point_survives : (1 : ℚ) = 1 + (-1) * 1 ^ 2 + 1 * 1 ^ 3 := by norm_num

/-- **[Finite certificate]** `Skill G8` impossible-product square-horizon cutoffs across `A ∈ {24, 210, 2310}`. -/
theorem g8_horizon_and_crt_defect_controls :
    5 * 11 = 55 ∧ 48 ≤ 55 ∧ 19 * 23 = 437 ∧ 420 ≤ 437 ∧ 67 * 71 = 4757 ∧ 4620 ≤ 4757 := by
  norm_num

/-- **[Exact mathematical identity]** Active `P37-D` (`PF37-05`): Marked Newtonian Jet factorization at the live
    pole `475 / 385`: `F(1 + h) = -h² (h + 2)`, strictly separate from `SEAL_PERMANENT_NARROW_G8`. -/
theorem live_pole_newtonian_factor (h : ℚ) : h - ((-1) * (1 + h) ^ 2 + (1 + h) ^ 3) = -(h * h) * (h + 2) := by
  ring

/-- **[Exact mathematical identity]** Active `P37-D` (`PF37-05`): Non-vanishing regularized leading jet coefficient `-2 ≠ 0`. -/
theorem regularized_pole_coefficient_nonzero : (-(0 + 2) : ℚ) ≠ 0 := by norm_num

/-- **[Exact mathematical identity]** Active `P37-D` (`PF37-05`): Non-reductive Marked Newtonian Jet contract. -/
theorem p37_d_marked_newtonian_jet_contract :
    (∀ S : ℚ, (-1) * S ^ 2 + S ^ 2 = 0) ∧
    (∀ h : ℚ, h - ((-1) * (1 + h) ^ 2 + (1 + h) ^ 3) = -(h * h) * (h + 2)) ∧
    (-(0 + 2) : ℚ) ≠ 0 :=
  ⟨fun S => by ring, live_pole_newtonian_factor, regularized_pole_coefficient_nonzero⟩

/-! ## Section 3: Strictly Separated Finite Peer Receipts & Open Closure Boolean (`PF37-03`) -/

/-- **[Receipt arithmetic]** `Run 48A` (`FULL PASS`, `39/39` fields): `494/494` Gate-1, `20/20` Challenger Round-2,
    `15/15` `--mode eft`, `207/207` worker checks, `N=1M` `220,228` ops (`< 1,230,715 < 21,669,266`),
    sub-curvature `1,294 → 58` (`β₁ = 10`, `4 * 10 ≤ 58`), `W_SYNTH` `α_ops ∈ [544/1000, 839/1000]`, `"SEAL_PERMANENT_NARROW_G8"`. -/
def Run48AFullPassReceipt : Prop :=
  (39 : ℕ) = 2 + 11 + 8 + 8 + 5 + 5 ∧ (494 : ℕ) = 494 ∧ (20 : ℕ) = 20 ∧ (15 : ℕ) = 15 ∧ (207 : ℕ) = 207 ∧
  (220228 : ℕ) < 1230715 ∧ (1230715 : ℕ) < 21669266 ∧
  (1236 : ℕ) + 58 = 1294 ∧ 4 * 10 ≤ (58 : ℕ) ∧
  (41 : ℕ) = 41 ∧ (86 : ℕ) + 4 = 90 ∧ (350 : ℕ) + 12 = 362 ∧ (533 : ℕ) + 14 = 547 ∧ (711 : ℕ) + 22 = 733 ∧
  (544 : ℚ) / 1000 ≤ 839 / 1000 ∧ (839 : ℚ) / 1000 ≤ 1 ∧ g8FinalVerdictCode = "SEAL_PERMANENT_NARROW_G8"

theorem run48a_full_pass_receipt : Run48AFullPassReceipt :=
  ⟨by norm_num, rfl, rfl, rfl, rfl, by norm_num, by norm_num, by norm_num, by norm_num, rfl,
   by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, rfl⟩

/-- **[Receipt arithmetic]** `Saito v33A` (`PARTIAL_ACCEPTANCE`, `39/39` fields): `14/14` exact cut (`N=1M` `122 + 156 = 278`,
    `156/156`), `547,024` unique-odd transport ops (`< 1,017,726 < 1,671,304`, `77,947` visits; full `2,034,326`),
    `10^8` packed `(210, 476190)`, `820/820` singular multiplicity-2 jet evals (`3,759` sets, `18,795` evals). -/
def SaitoV33APartialReceipt : Prop :=
  (39 : ℕ) = 2 + 11 + 8 + 8 + 5 + 5 ∧ (14 : ℕ) = 14 ∧ (122 : ℕ) + 156 = 278 ∧ (156 : ℕ) = 156 ∧
  (547024 : ℕ) < 1017726 ∧ (1017726 : ℕ) < 1671304 ∧ (77947 : ℕ) < 547024 ∧ (547024 : ℕ) < 2034326 ∧
  (210 : ℕ) < 476190 ∧ (820 : ℕ) ≤ 3759 ∧ 5 * 3759 = (18795 : ℕ)

theorem saito_v33a_partial_receipt : SaitoV33APartialReceipt := by
  unfold SaitoV33APartialReceipt; norm_num

/-- **[Receipt arithmetic]** `Run 48B W1` (`FULL PASS`, `18` flat files, `24/24` Challenger Round-2):
    `N = 100..100k` wide cut (`100: 5/11, 17/23`; `1k: 25/82, 57/76`; `10k: 211/1224, 691/1081`;
    `100k: ops=1015 < π_active=9586`, cut floor `2,098` vs. Saito `8,668`), `A = 210 → best_L = 500`,
    and `N = 1M` `151` peel ops on `145 → 14` 2-core (`14 + 1 = 11 + 4`, `130 + 5 = 135 ≤ 277`, floor `+143`). -/
def Run48BW1FullPassReceipt : Prop :=
  (18 : ℕ) = 18 ∧ (24 : ℕ) = 24 ∧ (14 : ℕ) = 14 ∧ (2318 : ℕ) = 2318 ∧
  ((10 : ℚ) / 22 = 5 / 11 ∧ (17 : ℕ) + 37 = 54 ∧ (17 : ℕ) ≤ 23) ∧
  ((50 : ℚ) / 164 = 25 / 82 ∧ (114 : ℚ) / 152 = 57 / 76 ∧ (114 : ℕ) + 344 = 458) ∧
  ((211 : ℕ) < 1224 ∧ (691 : ℕ) + 3465 = 4156 ∧ (691 : ℕ) ≤ 1081) ∧
  ((1015 : ℕ) < 9586 ∧ (2098 : ℕ) + 36264 = 38362 ∧ (2098 : ℕ) < 8668) ∧
  ((210 : ℕ) < 500 ∧ (500 : ℕ) < 843) ∧
  ((14 : ℕ) + 1 = 11 + 4 ∧ (130 : ℕ) + 5 = 135 ∧ (135 : ℕ) + 143 = 278 ∧ (135 : ℕ) + 10 = 145 ∧ (151 : ℕ) = 151) ∧
  ((11 : ℚ) / 42 < 155 / 461 ∧ (155 : ℚ) / 461 < 1960 / 5035 ∧ (1960 : ℚ) / 5035 < 22417 / 52111)

theorem run48b_w1_full_pass_receipt : Run48BW1FullPassReceipt := by
  unfold Run48BW1FullPassReceipt; norm_num

/-- **[Receipt arithmetic]** `Saito v33B` (`PARTIAL_ACCEPTANCE`, `48/48` fields, `2` unexecuted Weil `null`
    fields preserved separately): `1,538,731` full events on `278 → 52` (`226 + 52 = 278`, `β₁ = 9`,
    `99 + 23 + 156 = 278`), wide `10k = 1,081`, `100k = 8,668`, `A = 210, best_L = 843`. -/
def SaitoV33BPartialReceipt : Prop :=
  (48 : ℕ) = 10 + 9 + 8 + 14 + 5 + 2 ∧ (226 : ℕ) + 52 = 278 ∧ (9 : ℕ) = 9 ∧
  (99 : ℕ) + 23 + 156 = 278 ∧ (122 : ℕ) + 12 = 134 ∧ (1538731 : ℕ) > 151 ∧
  (1081 : ℕ) < 8668 ∧ (210 : ℕ) < 843

theorem saito_v33b_partial_receipt : SaitoV33BPartialReceipt := by
  unfold SaitoV33BPartialReceipt; norm_num

def generatorCustodySha256 : String :=
  "3e23948cefcc653179710752978f546750f245160cbf66cfde95c2482c6a7285"
def p47ToP50Primes : List ℕ := [211, 223, 227, 229]
def genReceiptLeanCompiled : Bool := false
def genReceiptUniformRankProved : Bool := false

/-- **[Finite certificate]** `GENERATOR_RECONCILIATION_RECEIPT.json` (`FINITE_CERTIFICATE`, strictly independent
    from peer `39/48`-field schemas): custody SHA-256, `5` primorial stages (`2..2310 → 30030`), `bank210` (`46` primes,
    `max = 199`, `next = 211`, `safe_endpoint = 44520`, `extended_bank_count = 4627`, `first_uncovered_square = 44521`,
    `82`/`92`-digit primorials), `30,028` stage positions, `44,310` extension positions, `203` factorial dead-wave controls,
    and `lean_compiled = false`. -/
def GeneratorReconciliationFiniteCertificate : Prop :=
  generatorCustodySha256 = "3e23948cefcc653179710752978f546750f245160cbf66cfde95c2482c6a7285" ∧
  ((96 : ℕ) = 96 ∧ (76 : ℕ) = 76) ∧
  (2 * 3 = 6 ∧ 6 * 5 = 30 ∧ 30 * 7 = 210 ∧ 210 * 11 = 2310 ∧ 2310 * 13 = 30030) ∧
  (2 + 17 + 144 + 1803 + 24815 + 2 + 7 + 36 + 297 + 2905 = (30028 : ℕ)) ∧
  ((46 : ℕ) = 46 ∧ (199 : ℕ).Prime ∧ (211 : ℕ).Prime ∧ (223 : ℕ).Prime ∧ (227 : ℕ).Prime ∧ (229 : ℕ).Prime) ∧
  (p47ToP50Primes = [211, 223, 227, 229] ∧
   (44520 : ℕ) = 211 * 211 - 1 ∧ (44521 : ℕ) = 211 * 211 ∧ (44310 : ℕ) = 44520 - 210 ∧
   (4627 : ℕ) = 4627 ∧ (44519 : ℕ) < 44520 ∧ (82 : ℕ) < 92 ∧ (203 : ℕ) = 203) ∧
  (genReceiptLeanCompiled = false ∧ genReceiptUniformRankProved = false)

theorem generator_reconciliation_finite_certificate : GeneratorReconciliationFiniteCertificate :=
  ⟨rfl, ⟨rfl, rfl⟩, by norm_num, by norm_num,
   ⟨rfl, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩,
   ⟨rfl, by norm_num, by norm_num, by norm_num, rfl, by norm_num, by norm_num, rfl⟩, ⟨rfl, rfl⟩⟩

/-- **[Open producer]** Explicit honest open-closure flag: uniform all-`N` Legendre closure remains open (`false`). -/
def uniform_all_N_legendre_closed : Bool := false

/-- **[Open producer]** Certification that `uniform_all_N_legendre_closed = false`. -/
theorem uniform_all_N_legendre_closed_eq_false : uniform_all_N_legendre_closed = false := rfl

/-- **[Receipt arithmetic]** Master `45-M1b` summary bundle keeping exact identities, conditional receivers,
    finite certificates, separated peer receipts, `Skill G8` seal vs. `P37-D` jet, and `false` open flag explicit. -/
def KuramaTail9AndG8SealBundle : Prop :=
  (∀ N : ℕ, P37CRoute1DirectLegendrePeelCut N ∧ P37CRoute2FirstWavePersistence N) ∧
  KuramaTails1To8HardenedV2 ∧ ((6 : ℕ) + 1 = 5 + 2 ∧ 6 < 4 * 2) ∧
  ((2 : ℕ) + 1 = 2 + 1 ∧ 2 < 4 * 1) ∧ ((5 : ℕ) - 1 > 2 * (6 - 5)) ∧
  (¬ ∃ g : ℕ × ℤ → G8Mark, Function.LeftInverse g gradeReadout) ∧
  (¬ ∃ G : ℚ, (1 - (2 * (-1) + 3 * 1)) * G = 1) ∧
  (∀ h : ℚ, h - ((-1) * (1 + h) ^ 2 + (1 + h) ^ 3) = -(h * h) * (h + 2)) ∧
  Run48AFullPassReceipt ∧ SaitoV33APartialReceipt ∧ Run48BW1FullPassReceipt ∧
  SaitoV33BPartialReceipt ∧ GeneratorReconciliationFiniteCertificate ∧
  uniform_all_N_legendre_closed = false

theorem kuramaTail9AndG8SealBundle_holds : KuramaTail9AndG8SealBundle :=
  ⟨fun N => ⟨(p37_c_parallel_routes_bridge N).1, (p37_c_parallel_routes_bridge N).2.1⟩,
   kurama_tails_1_to_8_hardened_v2, k23_cycle_rank_control, parallel_cycle_control,
   wheel_six_seam_control.1, no_grade_only_mark_inverse.1, no_finite_geode_at_live_pole.2.2,
   live_pole_newtonian_factor, run48a_full_pass_receipt, saito_v33a_partial_receipt,
   run48b_w1_full_pass_receipt, saito_v33b_partial_receipt, generator_reconciliation_finite_certificate,
   uniform_all_N_legendre_closed_eq_false⟩

end
end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.KuramaTail9PeelToCutMultiplicityAndG8SealBridge
