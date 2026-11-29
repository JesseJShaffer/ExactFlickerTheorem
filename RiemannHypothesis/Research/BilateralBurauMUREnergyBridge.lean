module

public import FTDM_Orthogonal_WaveModulator.BurauGapRepresentation
public import RiemannHypothesis.Research.ImaginaryCoordinateGridAndWaveShearBridge
public import RiemannHypothesis.Research.ImaginaryPrimePulseGeneratorBridge
public import RiemannHypothesis.Research.GaussianAnchorBisectionBridge

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.BilateralBurauMUREnergyBridge

@[expose] public section

open ExactFlickerTheorem.FTDM_Orthogonal_WaveModulator.BurauGapRepresentation
open ExactFlickerTheorem.Topologies.Domains.SignedIntegerDomains
open ExactFlickerTheorem.RiemannHypothesis.Research.ImaginaryModularSignatureAndSpeciesBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.GaussianSpeciesRSCAndHNFBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.ImaginaryCoordinateGridAndWaveShearBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.ImaginaryPrimePulseGeneratorBridge
open ExactFlickerTheorem.RiemannHypothesis.Research.GaussianAnchorBisectionBridge

/-!
# Bilateral 2-Arm Burau Tower, Cauchy-Schwarz Escape-Loop Floor & `GaussInt` MUR Bridge

Pure-discrete algebraic bridge (`0` real/complex/analysis imports, `LAW-4`/`LAW-5`-clean)
connecting `#049`/`#133` `BurauGapRepresentation`, `GaussGridCoord`, and centered `voronoiTileFinset`.
-/

-- SECTION 1: CYCLIC BILATERAL PRIMORIAL TOWER & SHIELD VS ANTISHIELD INFLATION

private lemma listQuadraticEnergy_cons_z (x : ℤ) (xs : List ℤ) :
    listQuadraticEnergy (x :: xs) = x ^ 2 + listQuadraticEnergy xs := rfl

theorem listQuadraticEnergy_nonneg : ∀ ds : List ℤ, 0 ≤ listQuadraticEnergy ds
  | [] => by simp [listQuadraticEnergy]
  | x :: xs => by rw [listQuadraticEnergy_cons_z]; linarith [sq_nonneg x, listQuadraticEnergy_nonneg xs]

theorem repeatStepList_sum_and_energy_z (q : ℕ) (ds : List ℤ) :
    (repeatStepList q ds).sum = (q : ℤ) * ds.sum ∧ listQuadraticEnergy (repeatStepList q ds) = (q : ℤ) * listQuadraticEnergy ds := by
  induction q with
  | zero => simp [repeatStepList, listQuadraticEnergy]
  | succ k ih => unfold listQuadraticEnergy at ih ⊢; simp only [repeatStepList, List.sum_append, List.map_append, ih.1, ih.2]; push_cast; exact ⟨by ring, by ring⟩

theorem repeatStepList_nonneg (q : ℕ) {ds : List ℤ} (hds : ∀ d ∈ ds, 0 ≤ d) : ∀ d ∈ repeatStepList q ds, 0 ≤ d := by
  induction q with
  | zero => simp [repeatStepList]
  | succ k ih => intro d hd; simp only [repeatStepList, List.mem_append] at hd; exact hd.elim (hds d) (ih d)

theorem coalesceAt_nonneg : ∀ (k : ℕ) {ds : List ℤ}, (∀ d ∈ ds, 0 ≤ d) → ∀ d ∈ coalesceAt k ds, 0 ≤ d
  | 0, [], _, _, hd => by simp [coalesceAt] at hd
  | 0, [_], hds, d, hd => by simpa [coalesceAt] using hds d hd
  | 0, d₁ :: d₂ :: _, hds, d, hd => by
    simp only [coalesceAt, List.mem_cons] at hd; rcases hd with rfl | hmem
    · linarith [hds d₁ List.mem_cons_self, hds d₂ (List.mem_cons_of_mem d₁ List.mem_cons_self)]
    · exact hds d (List.mem_cons_of_mem d₁ (List.mem_cons_of_mem d₂ hmem))
  | _ + 1, [], _, _, hd => by simp [coalesceAt] at hd
  | k + 1, d₀ :: _, hds, d, hd => by
    simp only [coalesceAt, List.mem_cons] at hd; rcases hd with rfl | hmem
    · exact hds d List.mem_cons_self
    · exact coalesceAt_nonneg k (fun x hx => hds x (List.mem_cons_of_mem d₀ hx)) d hmem

theorem localCoalesceEnergyGain_nonneg : ∀ (k : ℕ) {ds : List ℤ}, (∀ d ∈ ds, 0 ≤ d) → 0 ≤ localCoalesceEnergyGain k ds
  | 0, [], _ => by simp [localCoalesceEnergyGain]
  | 0, [_], _ => by simp [localCoalesceEnergyGain]
  | 0, d₁ :: d₂ :: _, hds => by unfold localCoalesceEnergyGain; nlinarith [hds d₁ List.mem_cons_self, hds d₂ (List.mem_cons_of_mem d₁ List.mem_cons_self)]
  | _ + 1, [], _ => by simp [localCoalesceEnergyGain]
  | k + 1, d₀ :: _, hds => localCoalesceEnergyGain_nonneg k (fun x hx => hds x (List.mem_cons_of_mem d₀ hx))

theorem coalesceSchedule_nonneg (indices : List ℕ) {ds : List ℤ} (hds : ∀ d ∈ ds, 0 ≤ d) :
    ∀ d ∈ coalesceSchedule indices ds, 0 ≤ d := by
  induction indices generalizing ds with
  | nil => exact hds
  | cons k ks ih => simp only [coalesceSchedule, List.foldl_cons]; exact ih (coalesceAt_nonneg k hds)

theorem coalesceScheduleEnergyGain_nonneg (indices : List ℕ) {ds : List ℤ} (hds : ∀ d ∈ ds, 0 ≤ d) :
    0 ≤ coalesceScheduleEnergyGain indices ds := by
  induction indices generalizing ds with
  | nil => simp [coalesceScheduleEnergyGain]
  | cons k ks ih => unfold coalesceScheduleEnergyGain; exact add_nonneg (localCoalesceEnergyGain_nonneg k hds) (ih (coalesceAt_nonneg k hds))

theorem primorialCoalesceStage_energy_conservation (q : ℕ) (strikeIndices : List ℕ) (ds : List ℤ) :
    (primorialBurauStage 1 q [] strikeIndices ds).sum = (q : ℤ) * ds.sum ∧
    listQuadraticEnergy (primorialBurauStage 1 q [] strikeIndices ds) =
      (q : ℤ) * listQuadraticEnergy ds + coalesceScheduleEnergyGain strikeIndices (repeatStepList q ds) ∧
    ((∀ d ∈ ds, 0 ≤ d) → (q : ℤ) * listQuadraticEnergy ds ≤ listQuadraticEnergy (primorialBurauStage 1 q [] strikeIndices ds)) := by
  have hlaw := primorialBurauStage_tower_and_cyclic_energy_laws 1 q [] strikeIndices [] 0 0 0 ds []
  have hbw0 : braidWordEnergyDelta ([] : List ℕ) (repeatStepList q ds) = 0 := rfl
  have hbw1 : burauBraidWord (1 : ℤ) [] (repeatStepList q ds) = repeatStepList q ds := rfl
  refine ⟨hlaw.1, ?_, fun hds => ?_⟩
  · rw [hlaw.2.1, hbw0, hbw1, add_zero]
  · rw [hlaw.2.1, hbw0, hbw1, add_zero]; linarith [coalesceScheduleEnergyGain_nonneg strikeIndices (repeatStepList_nonneg q hds)]

private lemma primorialStages_prod_nonneg : ∀ stages : List PrimorialStageSpec,
    0 ≤ (stages.map (fun x => (x.q : ℤ))).prod
  | [] => by simp
  | x :: xs => mul_nonneg (Int.natCast_nonneg x.q) (primorialStages_prod_nonneg xs)

theorem runPrimorialTower_coalesce_monotone (stages : List PrimorialStageSpec) (hbw : ∀ s ∈ stages, s.braidWord = []) :
    ∀ {ds : List ℤ}, (∀ d ∈ ds, 0 ≤ d) →
      (stages.map (fun s => (s.q : ℤ))).prod * listQuadraticEnergy ds ≤ listQuadraticEnergy (runPrimorialTower (1 : ℤ) stages ds) ∧
      (∀ d ∈ runPrimorialTower (1 : ℤ) stages ds, 0 ≤ d) := by
  induction stages with
  | nil => intro ds hds; exact ⟨by simp [runPrimorialTower], hds⟩
  | cons s rest ih =>
    intro ds hds; have hs_bw : s.braidWord = [] := hbw s List.mem_cons_self
    have hrest_bw : ∀ x ∈ rest, x.braidWord = [] := fun x hx => hbw x (List.mem_cons_of_mem s hx)
    have hst := primorialCoalesceStage_energy_conservation s.q s.strikeIndices ds
    have hst_nn : ∀ d ∈ primorialBurauStage 1 s.q s.braidWord s.strikeIndices ds, 0 ≤ d := by
      rw [hs_bw]; unfold primorialBurauStage burauBraidWord; simp only [List.foldl_nil]
      exact coalesceSchedule_nonneg s.strikeIndices (repeatStepList_nonneg s.q hds)
    obtain ⟨hrec_le, hrec_nn⟩ := ih hrest_bw hst_nn
    have hprod_nn : 0 ≤ (rest.map (fun x => (x.q : ℤ))).prod := primorialStages_prod_nonneg rest
    simp only [runPrimorialTower, List.map_cons, List.prod_cons]; refine ⟨?_, hrec_nn⟩
    have hmul : (rest.map (fun x => (x.q : ℤ))).prod * ((s.q : ℤ) * listQuadraticEnergy ds) ≤
        (rest.map (fun x => (x.q : ℤ))).prod * listQuadraticEnergy (primorialBurauStage 1 s.q s.braidWord s.strikeIndices ds) := by
      rw [hs_bw]; exact mul_le_mul_of_nonneg_left (hst.2.2 hds) hprod_nn
    calc ((s.q : ℤ) * (rest.map (fun x => (x.q : ℤ))).prod) * listQuadraticEnergy ds
        = (rest.map (fun x => (x.q : ℤ))).prod * ((s.q : ℤ) * listQuadraticEnergy ds) := by ring
      _ ≤ _ := le_trans hmul hrec_le

theorem coalesceCyclicHead_energy_law (d₀ d_last : ℤ) (rest : List ℤ) :
    (coalesceCyclicHead (d₀ :: d_last :: rest)).sum = (d₀ :: d_last :: rest).sum ∧
    listQuadraticEnergy (coalesceCyclicHead (d₀ :: d_last :: rest)) = listQuadraticEnergy (d₀ :: d_last :: rest) + 2 * d₀ * d_last ∧
    (0 ≤ d₀ → 0 ≤ d_last → listQuadraticEnergy (d₀ :: d_last :: rest) ≤ listQuadraticEnergy (coalesceCyclicHead (d₀ :: d_last :: rest))) := by
  have hlaw := primorialBurauStage_tower_and_cyclic_energy_laws 1 1 [] [] [] d₀ d_last 0 [] rest
  refine ⟨hlaw.2.2.1, hlaw.2.2.2.1, fun h0 hl => ?_⟩; rw [hlaw.2.2.2.1]; nlinarith

theorem bilateral_shield_vs_antishield_congruence (q E x : ℤ) :
    (q ∣ E → (q ∣ E - x ↔ q ∣ x)) ∧ (¬ (q ∣ E) → ¬ (q ∣ x ∧ q ∣ E - x)) :=
  ⟨fun ⟨k, hk⟩ => ⟨fun ⟨m, hm⟩ => ⟨k - m, by linear_combination hk - hm⟩, fun ⟨m, hm⟩ => ⟨k - m, by linear_combination hk - hm⟩⟩,
   fun hnd ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ => hnd ⟨a + b, by linear_combination ha + hb⟩⟩

theorem cyclic_primorial_w6_to_w30_shield_vs_antishield_witness :
    let shieldOut := primorialBurauStage (1 : ℤ) 5 [] [0, 6] [4, 2]
    let antiOut := primorialBurauStage (1 : ℤ) 5 [] [0, 2] [6]
    shieldOut = [6, 4, 2, 4, 2, 4, 6, 2] ∧ shieldOut.sum = 30 ∧ listQuadraticEnergy shieldOut = 132 ∧
    5 * listQuadraticEnergy shieldOut ≤ 7 * (5 * listQuadraticEnergy [4, 2]) ∧
    antiOut = [12, 6, 12] ∧ antiOut.sum = 30 ∧ listQuadraticEnergy antiOut = 324 ∧
    5 * listQuadraticEnergy antiOut ≤ 11 * (5 * listQuadraticEnergy [6]) ∧ listQuadraticEnergy shieldOut < listQuadraticEnergy antiOut := by
  dsimp only; refine ⟨rfl, ?_, ?_, ?_, rfl, ?_, ?_, ?_, ?_⟩ <;>
    (simp only [primorialBurauStage, burauBraidWord, repeatStepList, coalesceSchedule, coalesceAt, listQuadraticEnergy,
      List.foldl_cons, List.foldl_nil, List.nil_append, List.cons_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; norm_num)

-- SECTION 2: CAUCHY-SCHWARZ ESCAPE-LOOP FLOOR, STRICT HEADROOM & `BUR-GUARD-1`

def pairwiseSqDiffSum : List ℤ → ℤ
  | [] => 0 | x :: xs => (xs.map (fun y => (x - y) ^ 2)).sum + pairwiseSqDiffSum xs

private lemma list_sum_sq_sub_eq (x : ℤ) : ∀ xs : List ℤ,
    (xs.map (fun y => (x - y) ^ 2)).sum = (xs.length : ℤ) * x ^ 2 - 2 * x * xs.sum + listQuadraticEnergy xs
  | [] => by simp [listQuadraticEnergy]
  | y :: ys => by have ih := list_sum_sq_sub_eq x ys; simp only [List.map_cons, List.sum_cons, List.length_cons, listQuadraticEnergy_cons_z] at ih ⊢; push_cast; linarith

private lemma list_map_sq_nonneg {α : Type*} (f : α → ℤ) : ∀ xs : List α, 0 ≤ (xs.map (fun y => (f y) ^ 2)).sum
  | [] => by simp | y :: ys => by simp only [List.map_cons, List.sum_cons]; linarith [sq_nonneg (f y), list_map_sq_nonneg f ys]

theorem pairwiseSqDiffSum_nonneg : ∀ ds : List ℤ, 0 ≤ pairwiseSqDiffSum ds
  | [] => by simp [pairwiseSqDiffSum] | x :: xs => by unfold pairwiseSqDiffSum; exact add_nonneg (list_map_sq_nonneg (fun y => x - y) xs) (pairwiseSqDiffSum_nonneg xs)

theorem listQuadraticEnergy_cauchy_schwarz_identity : ∀ ds : List ℤ,
    (ds.length : ℤ) * listQuadraticEnergy ds - ds.sum ^ 2 = pairwiseSqDiffSum ds
  | [] => by simp [listQuadraticEnergy, pairwiseSqDiffSum]
  | x :: xs => by
    have ih := listQuadraticEnergy_cauchy_schwarz_identity xs
    simp only [List.length_cons, List.sum_cons, pairwiseSqDiffSum]; rw [listQuadraticEnergy_cons_z, list_sum_sq_sub_eq x xs]; push_cast; linarith

theorem listQuadraticEnergy_cauchy_schwarz_floor (ds : List ℤ) : ds.sum ^ 2 ≤ (ds.length : ℤ) * listQuadraticEnergy ds := by
  linarith [listQuadraticEnergy_cauchy_schwarz_identity ds, pairwiseSqDiffSum_nonneg ds]

private lemma sum_sq_sub_ge_one_of_mem_ne (x b : ℤ) (hne : x ≠ b) : ∀ xs : List ℤ, b ∈ xs → 1 ≤ (xs.map (fun y => (x - y) ^ 2)).sum
  | [], hb => by cases hb
  | y :: ys, hb => by
    simp only [List.map_cons, List.sum_cons]; rcases List.mem_cons.mp hb with rfl | hmem
    · have h1 : 1 ≤ (x - b) ^ 2 := by
        rcases lt_or_gt_of_ne (sub_ne_zero.mpr hne) with hlt | hgt
        · have : x - b ≤ -1 := Int.le_sub_one_of_lt hlt; nlinarith
        · have : 1 ≤ x - b := Int.add_one_le_of_lt hgt; nlinarith
      linarith [h1, list_map_sq_nonneg (fun z => x - z) ys]
    · linarith [sum_sq_sub_ge_one_of_mem_ne x b hne ys hmem, sq_nonneg (x - y)]

theorem pairwiseSqDiffSum_pos_of_ne : ∀ {ds : List ℤ} {a b : ℤ}, a ∈ ds → b ∈ ds → a ≠ b → 1 ≤ pairwiseSqDiffSum ds
  | [], _, _, ha, _, _ => by cases ha
  | x :: xs, a, b, ha, hb, hne => by
    unfold pairwiseSqDiffSum; rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
    · exact absurd rfl hne
    · linarith [sum_sq_sub_ge_one_of_mem_ne a b hne xs hb', pairwiseSqDiffSum_nonneg xs]
    · linarith [sum_sq_sub_ge_one_of_mem_ne b a hne.symm xs ha', pairwiseSqDiffSum_nonneg xs]
    · linarith [list_map_sq_nonneg (fun y => x - y) xs, pairwiseSqDiffSum_pos_of_ne ha' hb' hne]

theorem listQuadraticEnergy_cauchy_schwarz_strict (ds : List ℤ) {a b : ℤ} (ha : a ∈ ds) (hb : b ∈ ds) (hne : a ≠ b) :
    ds.sum ^ 2 < (ds.length : ℤ) * listQuadraticEnergy ds := by
  linarith [listQuadraticEnergy_cauchy_schwarz_identity ds, pairwiseSqDiffSum_pos_of_ne ha hb hne]

def pairwiseProdSum : List ℤ → ℤ
  | [] => 0 | x :: xs => x * xs.sum + pairwiseProdSum xs

def countPosGaps : List ℤ → ℕ
  | [] => 0 | d :: rest => (if 0 < d then 1 else 0) + countPosGaps rest

private lemma list_sum_nonneg_of_mem : ∀ {ds : List ℤ}, (∀ d ∈ ds, 0 ≤ d) → 0 ≤ ds.sum
  | [], _ => by simp | x :: xs, hds => by simp only [List.sum_cons]; exact add_nonneg (hds x List.mem_cons_self) (list_sum_nonneg_of_mem fun y hy => hds y (List.mem_cons_of_mem x hy))

private lemma pairwiseProdSum_nonneg : ∀ {ds : List ℤ}, (∀ d ∈ ds, 0 ≤ d) → 0 ≤ pairwiseProdSum ds
  | [], _ => by simp [pairwiseProdSum]
  | x :: xs, hds => by
    have hxs : ∀ y ∈ xs, 0 ≤ y := fun y hy => hds y (List.mem_cons_of_mem x hy)
    unfold pairwiseProdSum; exact add_nonneg (mul_nonneg (hds x List.mem_cons_self) (list_sum_nonneg_of_mem hxs)) (pairwiseProdSum_nonneg hxs)

theorem listQuadraticEnergy_sum_sq_sub_eq : ∀ ds : List ℤ, ds.sum ^ 2 - listQuadraticEnergy ds = 2 * pairwiseProdSum ds
  | [] => by simp [listQuadraticEnergy, pairwiseProdSum]
  | x :: xs => by have ih := listQuadraticEnergy_sum_sq_sub_eq xs; simp only [List.sum_cons, pairwiseProdSum]; rw [listQuadraticEnergy_cons_z]; linarith

private lemma sum_ge_one_of_countPosGaps : ∀ {ds : List ℤ}, (∀ d ∈ ds, 0 ≤ d) → 1 ≤ countPosGaps ds → 1 ≤ ds.sum
  | [], _, hc => by simp [countPosGaps] at hc
  | d :: rest, hds, hc => by
    have hrest : ∀ y ∈ rest, 0 ≤ y := fun y hy => hds y (List.mem_cons_of_mem d hy)
    simp only [List.sum_cons]; by_cases hd : 0 < d
    · linarith [Int.add_one_le_of_lt hd, list_sum_nonneg_of_mem hrest]
    · have hc' : 1 ≤ countPosGaps rest := by unfold countPosGaps at hc; rw [ite_eq_right hd, zero_add] at hc; exact hc
      linarith [hds d List.mem_cons_self, sum_ge_one_of_countPosGaps hrest hc']

private lemma pairwiseProdSum_ge_one_of_two_pos : ∀ {ds : List ℤ}, (∀ d ∈ ds, 0 ≤ d) → 2 ≤ countPosGaps ds → 1 ≤ pairwiseProdSum ds
  | [], _, hc => by simp [countPosGaps] at hc
  | d :: rest, hds, hc => by
    have hrest : ∀ y ∈ rest, 0 ≤ y := fun y hy => hds y (List.mem_cons_of_mem d hy)
    unfold pairwiseProdSum; by_cases hcr : 2 ≤ countPosGaps rest
    · exact le_add_of_nonneg_of_le (mul_nonneg (hds d List.mem_cons_self) (list_sum_nonneg_of_mem hrest)) (pairwiseProdSum_ge_one_of_two_pos hrest hcr)
    · have hd_pos : 0 < d := by by_contra hnd; unfold countPosGaps at hc; rw [ite_eq_right hnd, zero_add] at hc; exact hcr hc
      have hcr1 : 1 ≤ countPosGaps rest := by
        unfold countPosGaps at hc; rw [ite_eq_left hd_pos] at hc
        exact Nat.le_of_add_le_add_left (by simpa [Nat.add_comm] using hc : 1 + 1 ≤ 1 + countPosGaps rest)
      have h1d : 1 ≤ d := Int.add_one_le_of_lt hd_pos; have h1s : 1 ≤ rest.sum := sum_ge_one_of_countPosGaps hrest hcr1
      have hmul : 1 ≤ d * rest.sum := by nlinarith
      linarith [pairwiseProdSum_nonneg hrest]

theorem listQuadraticEnergy_strict_headroom {ds : List ℤ} (hds : ∀ d ∈ ds, 0 ≤ d) (hc : 2 ≤ countPosGaps ds) :
    listQuadraticEnergy ds < ds.sum ^ 2 ∧ 2 ≤ ds.length := by
  have hlt : listQuadraticEnergy ds < ds.sum ^ 2 := by linarith [listQuadraticEnergy_sum_sq_sub_eq ds, pairwiseProdSum_ge_one_of_two_pos hds hc]
  have hcs := listQuadraticEnergy_cauchy_schwarz_floor ds; have hq := listQuadraticEnergy_nonneg ds
  refine ⟨hlt, ?_⟩; by_contra hlt2
  have hlen1 : (ds.length : ℤ) ≤ 1 := by exact_mod_cast Nat.lt_of_not_ge hlt2 |> Nat.lt_succ_iff.mp
  linarith [mul_le_mul_of_nonneg_right hlen1 hq]

theorem cauchy_schwarz_witness_floor_le {ds : List ℤ} {K m : ℕ}
    (hlen : ds.length = K + 1) (hm : (m : ℤ) * listQuadraticEnergy ds < ds.sum ^ 2) : m ≤ K := by
  have hcs := listQuadraticEnergy_cauchy_schwarz_floor ds; have hq := listQuadraticEnergy_nonneg ds; rw [hlen] at hcs
  have hlt : (m : ℤ) * listQuadraticEnergy ds < ((K + 1 : ℕ) : ℤ) * listQuadraticEnergy ds := lt_of_lt_of_le hm hcs
  by_contra hnot; have hge : ((K + 1 : ℕ) : ℤ) ≤ (m : ℤ) := by exact_mod_cast Nat.succ_le_of_lt (Nat.lt_of_not_ge hnot)
  linarith [mul_le_mul_of_nonneg_right hge hq]

theorem bur_guard_1_q3_inflation_and_trajectory_witness (d₁ d₂ d₃ : ℤ)
    (h1 : 0 ≤ d₁) (h2 : 0 ≤ d₂) (h3 : 0 ≤ d₃) (q : ℕ) (hq : 3 ≤ q) (d : ℤ) :
    (d₁ + d₂) ^ 2 ≤ 2 * (d₁ ^ 2 + d₂ ^ 2) ∧ (d₁ + d₂ + d₃) ^ 2 ≤ 3 * (d₁ ^ 2 + d₂ ^ 2 + d₃ ^ 2) ∧
    ((q : ℤ) + 2) * d ^ 2 ≤ ((q : ℤ) + 6) * d ^ 2 ∧ ((q : ℤ) + 6) * d ^ 2 ≤ 3 * ((q : ℤ) * d ^ 2) ∧
    (3 ∣ (210 : ℤ) ∧ 3 ∣ (2310 : ℤ) ∧ 3 ∣ (5040 : ℤ) ∧ ¬ (3 ∣ (5042 : ℤ)) ∧ ¬ (3 ∣ (5044 : ℤ))) ∧
    ((28 : ℤ) * 1472 < (210 - 6 : ℤ) ^ 2 ∧ (210 - 6 : ℤ) ^ 2 ≤ (38 + 1 : ℤ) * 1472) ∧
    ((141 : ℤ) * 37448 < (2310 - 6 : ℤ) ^ 2 ∧ (2310 - 6 : ℤ) ^ 2 ≤ (228 + 1 : ℤ) * 37448) ∧
    ((203 : ℤ) * 124404 < (5040 - 6 : ℤ) ^ 2 ∧ (5040 - 6 : ℤ) ^ 2 ≤ (368 + 1 : ℤ) * 124404) := by
  have _ := And.intro h1 (And.intro h2 h3)
  have hqZ : (3 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq
  have hd2 : 0 ≤ d ^ 2 := sq_nonneg d
  refine ⟨by nlinarith [sq_nonneg (d₁ - d₂)], by nlinarith [sq_nonneg (d₁ - d₂), sq_nonneg (d₂ - d₃), sq_nonneg (d₁ - d₃)],
    by nlinarith, by nlinarith, ⟨⟨70, by norm_num⟩, ⟨770, by norm_num⟩, ⟨1680, by norm_num⟩, ?_, ?_⟩,
    ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
  · intro ⟨k, hk⟩; have hm : (5042 : ℤ) % 3 = 0 := Int.emod_eq_zero_of_dvd ⟨k, hk⟩; norm_num at hm
  · intro ⟨k, hk⟩; have hm : (5044 : ℤ) % 3 = 0 := Int.emod_eq_zero_of_dvd ⟨k, hk⟩; norm_num at hm

-- SECTION 3: `GaussInt` BURAU BRAID INSTANTIATION & `BUR-GUARD-2`

theorem gaussInt_burau_two_beat_and_yang_baxter (t : GaussInt) (word : List ℕ) (k m : ℕ) (ds : List GaussInt) :
    (burauBraidWord t word ds).length = ds.length ∧ (burauBraidWord t word ds).sum = ds.sum ∧
    burauAt (1 : GaussInt) k (burauAt (1 : GaussInt) k ds) = ds ∧
    burauAt t k (burauAt t (k + (m + 2)) ds) = burauAt t (k + (m + 2)) (burauAt t k ds) ∧
    (k + 4 ≤ ds.length → burauAt t k (burauAt t (k + 1) (burauAt t k ds)) = burauAt t (k + 1) (burauAt t k (burauAt t (k + 1) ds))) := by
  have hinv := burauBraidWord_length_and_span_invariant t word ds; have hrel := burauAt_involution_yang_baxter_and_far_comm t k m ds
  exact ⟨hinv.1, hinv.2, hrel.1, hrel.2.1, hrel.2.2⟩

theorem burauHead3_gaussI_two_step (d₁ d₂ d₃ : GaussInt) (rest : List GaussInt) :
    burauHead3 gaussI (burauHead3 gaussI (d₁ :: d₂ :: d₃ :: rest)) = (d₁ + ⟨1, -1⟩ * d₂) :: (-d₂) :: (⟨1, 1⟩ * d₂ + d₃) :: rest := by
  simp only [burauHead3]; refine congrArg₂ List.cons ?_ (congrArg₂ List.cons ?_ (congrArg₂ List.cons ?_ rfl)) <;> (ext <;> simp [gaussI] <;> ring)

theorem burauAt_gaussI_four_beat : ∀ (k : ℕ) (ds : List GaussInt),
    burauAt gaussI k (burauAt gaussI k (burauAt gaussI k (burauAt gaussI k ds))) = ds
  | 0, [] => rfl | 0, [_] => rfl | 0, [_, _] => rfl
  | 0, _ :: _ :: _ :: _ => by simp only [burauAt, burauHead3]; refine congrArg₂ List.cons ?_ (congrArg₂ List.cons ?_ (congrArg₂ List.cons ?_ rfl)) <;> (ext <;> simp [gaussI] <;> ring)
  | _ + 1, [] => rfl | k + 1, d :: rest => by simp only [burauAt]; exact congrArg (d :: ·) (burauAt_gaussI_four_beat k rest)

def localBurauHolomorphicDeltaI : ℕ → List GaussInt → GaussInt
  | 0, d₁ :: d₂ :: d₃ :: _ => 2 * d₂ * (d₁ - d₂ + gaussI * d₃) | 0, _ => 0 | _ + 1, [] => 0 | k + 1, _ :: rest => localBurauHolomorphicDeltaI k rest
def listHermitianEnergy (ds : List GaussInt) : ℤ := (ds.map gaussNormSq).sum
def localBurauHermitianDeltaI : ℕ → List GaussInt → ℤ
  | 0, d₁ :: d₂ :: d₃ :: _ => 2 * gaussNormSq d₂ + 2 * (d₁.re * d₂.re + d₁.im * d₂.im) + 2 * (d₂.re * d₃.im - d₂.im * d₃.re)
  | 0, _ => 0 | _ + 1, [] => 0 | k + 1, _ :: rest => localBurauHermitianDeltaI k rest

theorem bur_guard_2_holomorphic_vs_hermitian_energy_laws : ∀ (k : ℕ) (ds : List GaussInt),
    listQuadraticEnergy (burauAt gaussI k ds) = listQuadraticEnergy ds + localBurauHolomorphicDeltaI k ds ∧
    listHermitianEnergy (burauAt gaussI k ds) = listHermitianEnergy ds + localBurauHermitianDeltaI k ds
  | 0, [] => by simp [burauAt, burauHead3, listQuadraticEnergy, localBurauHolomorphicDeltaI, listHermitianEnergy, localBurauHermitianDeltaI]
  | 0, [_] => by simp [burauAt, burauHead3, listQuadraticEnergy, localBurauHolomorphicDeltaI, listHermitianEnergy, localBurauHermitianDeltaI]
  | 0, [_, _] => by simp [burauAt, burauHead3, listQuadraticEnergy, localBurauHolomorphicDeltaI, listHermitianEnergy, localBurauHermitianDeltaI]
  | 0, _ :: _ :: _ :: _ => by
    have h2re : (2 : GaussInt).re = 2 := rfl
    have h2im : (2 : GaussInt).im = 0 := rfl
    constructor
    · simp only [burauAt, burauHead3, listQuadraticEnergy, localBurauHolomorphicDeltaI, List.map_cons, List.sum_cons, pow_two]
      ext <;> simp [gaussI, h2re, h2im] <;> ring
    · simp only [burauAt, burauHead3, listHermitianEnergy, localBurauHermitianDeltaI, List.map_cons, List.sum_cons, gaussNormSq, gaussI,
        gauss_add_re, gauss_add_im, gauss_neg_re, gauss_neg_im, gauss_mul_re, gauss_mul_im]
      ring
  | _ + 1, [] => by simp [burauAt, localBurauHolomorphicDeltaI, localBurauHermitianDeltaI]
  | k + 1, _ :: rest => by
    obtain ⟨ih1, ih2⟩ := bur_guard_2_holomorphic_vs_hermitian_energy_laws k rest; refine ⟨?_, ?_⟩
    · unfold listQuadraticEnergy at ih1 ⊢; simp only [burauAt, localBurauHolomorphicDeltaI, List.map_cons, List.sum_cons]; rw [ih1]; ring
    · unfold listHermitianEnergy at ih2 ⊢; simp only [burauAt, localBurauHermitianDeltaI, List.map_cons, List.sum_cons]; rw [ih2]; ring

theorem bur_guard_2_mismatch_witness :
    let ds : List GaussInt := [⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩]
    localBurauHolomorphicDeltaI 0 ds = 0 ∧ localBurauHermitianDeltaI 0 ds = 4 ∧
    listQuadraticEnergy (burauAt gaussI 0 ds) = listQuadraticEnergy ds ∧ listHermitianEnergy (burauAt gaussI 0 ds) ≠ listHermitianEnergy ds := by
  dsimp only; have hlaw := bur_guard_2_holomorphic_vs_hermitian_energy_laws 0 [⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩]
  have hhol : localBurauHolomorphicDeltaI 0 [⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩] = 0 := by unfold localBurauHolomorphicDeltaI; ext <;> simp [gaussI]
  have hherm : localBurauHermitianDeltaI 0 [⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩] = 4 := by unfold localBurauHermitianDeltaI gaussNormSq; norm_num
  exact ⟨hhol, hherm, by rw [hlaw.1, hhol, add_zero], by rw [hlaw.2, hherm]; norm_num⟩

-- SECTION 4: 2D `(re, im)` TOROIDAL MUR ORDERING ON CENTERED VORONOI TILES

def gaussReImLt (a b : GaussInt) : Prop := a.re < b.re ∨ (a.re = b.re ∧ a.im < b.im)
def gaussLexLt (a b : GaussInt) : Prop := gaussNormSq a < gaussNormSq b ∨ (gaussNormSq a = gaussNormSq b ∧ gaussReImLt a b)
def linearAdjGaps : List ℕ → List ℤ
  | [] => [] | [_] => [] | a :: b :: rest => ((b : ℤ) - (a : ℤ)) :: linearAdjGaps (b :: rest)
def cyclicGapsFromIndices (N : ℕ) : List ℕ → List ℤ
  | [] => [] | [_] => [(N : ℤ)]
  | i₀ :: i₁ :: rest => linearAdjGaps (i₀ :: i₁ :: rest) ++ [(N : ℤ) + (i₀ : ℤ) - (((i₁ :: rest).getLast (List.cons_ne_nil i₁ rest)) : ℤ)]

private lemma linearAdjGaps_sum : ∀ (a : ℕ) (xs : List ℕ) (hne : (a :: xs) ≠ []), (linearAdjGaps (a :: xs)).sum = (((a :: xs).getLast hne : ℤ) - (a : ℤ))
  | _, [], _ => by simp [linearAdjGaps]
  | a, b :: ys, _ => by have ih := linearAdjGaps_sum b ys (List.cons_ne_nil b ys); simp only [linearAdjGaps, List.sum_cons] at ih ⊢; rw [ih, List.getLast_cons (List.cons_ne_nil b ys)]; ring

theorem cyclicGapsFromIndices_sum (N : ℕ) : ∀ (i₀ : ℕ) (rest : List ℕ), (cyclicGapsFromIndices N (i₀ :: rest)).sum = (N : ℤ)
  | _, [] => by simp [cyclicGapsFromIndices]
  | i₀, i₁ :: ys => by
    unfold cyclicGapsFromIndices
    rw [List.sum_append, linearAdjGaps_sum i₀ (i₁ :: ys) (List.cons_ne_nil i₀ (i₁ :: ys)), List.getLast_cons (List.cons_ne_nil i₁ ys)]
    simp only [List.sum_cons, List.sum_nil]; ring

def coprimeByPrimes (ps : List GaussInt) (z : GaussInt) : Bool := ps.all (fun p => bPulseGauss p z == 0)
def toroidalBilateralIndices (ps : List GaussInt) (A : GaussInt) : List GaussInt → ℕ → List ℕ
  | [], _ => []
  | r :: rest, idx => if coprimeByPrimes ps (A - r) && coprimeByPrimes ps (A + r) then idx :: toroidalBilateralIndices ps A rest (idx + 1) else toroidalBilateralIndices ps A rest (idx + 1)
def toroidalMUREnergy (N : ℕ) (ps : List GaussInt) (A : GaussInt) (ordered : List GaussInt) : ℤ :=
  listQuadraticEnergy (cyclicGapsFromIndices N (toroidalBilateralIndices ps A ordered 0))
def gaussReImLtBool (a b : GaussInt) : Bool := if a.re < b.re then true else if a.re = b.re then (if a.im < b.im then true else false) else false
def gaussLexLtBool (a b : GaussInt) : Bool := if gaussNormSq a < gaussNormSq b then true else if gaussNormSq a = gaussNormSq b then gaussReImLtBool a b else false
def isStrictlySortedReIm : List GaussInt → Bool
  | [] => true | [_] => true | a :: b :: rest => gaussReImLtBool a b && isStrictlySortedReIm (b :: rest)
def isStrictlySortedLex : List GaussInt → Bool
  | [] => true | [_] => true | a :: b :: rest => gaussLexLtBool a b && isStrictlySortedLex (b :: rest)
def allSelfVoronoi (V : GaussInt) (l : List GaussInt) : Bool := l.all (fun z => voronoiResidue V z == z)

private lemma gaussReImLt_trans {a b c : GaussInt} (hab : gaussReImLt a b) (hbc : gaussReImLt b c) : gaussReImLt a c := by
  rcases hab with h1 | ⟨h1, h2⟩ <;> rcases hbc with h3 | ⟨h3, h4⟩
  · exact Or.inl (lt_trans h1 h3)
  · exact Or.inl (h3 ▸ h1)
  · exact Or.inl (h1 ▸ h3)
  · exact Or.inr ⟨h1.trans h3, lt_trans h2 h4⟩

private lemma gaussLexLt_trans {a b c : GaussInt} (hab : gaussLexLt a b) (hbc : gaussLexLt b c) : gaussLexLt a c := by
  rcases hab with h1 | ⟨h1, h2⟩ <;> rcases hbc with h3 | ⟨h3, h4⟩
  · exact Or.inl (lt_trans h1 h3)
  · exact Or.inl (h3 ▸ h1)
  · exact Or.inl (h1 ▸ h3)
  · exact Or.inr ⟨h1.trans h3, gaussReImLt_trans h2 h4⟩

private lemma gaussReImLtBool_eq_true {a b : GaussInt} : gaussReImLtBool a b = true → gaussReImLt a b := by
  unfold gaussReImLtBool; split_ifs with h1 h2 h3
  · exact fun _ => Or.inl h1
  · exact fun _ => Or.inr ⟨h2, h3⟩
  · intro h; cases h
  · intro h; cases h

private lemma gaussLexLtBool_eq_true {a b : GaussInt} : gaussLexLtBool a b = true → gaussLexLt a b := by
  unfold gaussLexLtBool; split_ifs with h1 h2
  · exact fun _ => Or.inl h1
  · exact fun h => Or.inr ⟨h2, gaussReImLtBool_eq_true h⟩
  · intro h; cases h

private lemma pairwise_of_chain_bool {R : GaussInt → GaussInt → Prop}
    (htr : ∀ a b c, R a b → R b c → R a c) (cmp : GaussInt → GaussInt → Bool) (hcmp : ∀ a b, cmp a b = true → R a b) :
    ∀ l : List GaussInt, ∀ (check : List GaussInt → Bool), (check [] = true) → (∀ x, check [x] = true) →
      (∀ a b rest, check (a :: b :: rest) = (cmp a b && check (b :: rest))) → check l = true → l.Pairwise R
  | [], _, _, _, _, _ => List.Pairwise.nil | [x], _, _, _, _, _ => List.pairwise_singleton R x
  | a :: b :: rest, check, h0, h1, h2, hchk => by
    rw [h2, Bool.and_eq_true] at hchk; have ih := pairwise_of_chain_bool htr cmp hcmp (b :: rest) check h0 h1 h2 hchk.2
    have hab : R a b := hcmp a b hchk.1; refine List.pairwise_cons.mpr ⟨fun z hz => ?_, ih⟩
    rcases List.mem_cons.mp hz with rfl | hmem
    · exact hab
    · exact htr a b z hab ((List.pairwise_cons.mp ih).1 z hmem)

private lemma toFinset_card_of_pairwise_ne : ∀ {l : List GaussInt}, l.Pairwise (· ≠ ·) → l.toFinset.card = l.length
  | [], _ => rfl
  | x :: xs, h => by
    rw [List.pairwise_cons] at h; have hx : x ∉ xs.toFinset := by simp only [List.mem_toFinset]; exact fun hm => h.1 x hm rfl
    rw [List.toFinset_cons, Finset.card_insert_of_notMem hx, toFinset_card_of_pairwise_ne h.2, List.length_cons]

private lemma toFinset_eq_voronoiTileFinset_of_sorted {V : GaussInt} (hV : V ≠ 0)
    (l : List GaussInt) (hs : allSelfVoronoi V l = true) (hpw : l.Pairwise (· ≠ ·)) (hlen : l.length = (gaussNormSq V).toNat) :
    l.toFinset = voronoiTileFinset V := by
  have hsub : l.toFinset ⊆ voronoiTileFinset V := by
    intro z hz; rw [List.mem_toFinset] at hz; unfold allSelfVoronoi at hs; rw [List.all_eq_true] at hs
    exact (by simpa using hs z hz : voronoiResidue V z = z) ▸ voronoiResidue_mem_voronoiTileFinset hV z
  have hcard : (voronoiTileFinset V).card ≤ l.toFinset.card := by rw [voronoiTileFinset_card hV, toFinset_card_of_pairwise_ne hpw, hlen]
  by_contra hne
  have hex : ∃ x ∈ voronoiTileFinset V, x ∉ l.toFinset := by by_contra hnot; push Not at hnot; exact hne (Finset.Subset.antisymm hsub fun x hx => hnot x hx)
  rcases hex with ⟨x, hxt, hxs⟩; have hle := Finset.card_le_card (Finset.insert_subset_iff.mpr ⟨hxt, hsub⟩)
  rw [Finset.card_insert_of_notMem hxs] at hle; linarith

def centeredBoxStripeIndex (R : ℕ) (i j : ℤ) : ℤ := (i + (R : ℤ)) * (2 * (R : ℤ) + 1) + (j + (R : ℤ))

theorem centeredBox_stripe_periodicity (R : ℕ) (i j : ℤ)
    (hi : -(R : ℤ) ≤ i ∧ i ≤ (R : ℤ)) (hj : -(R : ℤ) ≤ j ∧ j ≤ (R : ℤ)) :
    let H : ℤ := 2 * (R : ℤ) + 1; let z : GaussInt := ⟨i, j⟩
    centeredBoxStripeIndex R i (j + 1) = centeredBoxStripeIndex R i j + 1 ∧ centeredBoxStripeIndex R (i + 1) j = centeredBoxStripeIndex R i j + H ∧
    (2 * gaussNormSq z ≤ gaussNormSq ⟨H, 0⟩) ∧ (ofGaussGridCoord (toGaussGridCoord ⟨H, 0⟩ z) = z) := by
  dsimp only; have hH0 : (⟨2 * (R : ℤ) + 1, 0⟩ : GaussInt) ≠ 0 := by intro h0; have hre := congrArg GaussInt.re h0; simp only [gauss_zero_re] at hre; linarith [Int.natCast_nonneg R]
  refine ⟨by unfold centeredBoxStripeIndex; ring, by unfold centeredBoxStripeIndex; ring, ?_, ofGaussGridCoord_toGaussGridCoord hH0 ⟨i, j⟩⟩
  unfold gaussNormSq; dsimp only; have hR : (0 : ℤ) ≤ (R : ℤ) := Int.natCast_nonneg R
  have hi2 : i * i ≤ (R : ℤ) * (R : ℤ) := by nlinarith [hi.1, hi.2]
  have hj2 : j * j ≤ (R : ℤ) * (R : ℤ) := by nlinarith [hj.1, hj.2]
  nlinarith

def tile50_reim : List GaussInt := [⟨-4, 0⟩, ⟨-3, -1⟩, ⟨-3, 0⟩, ⟨-3, 1⟩, ⟨-2, -2⟩, ⟨-2, -1⟩, ⟨-2, 0⟩, ⟨-2, 1⟩, ⟨-2, 2⟩, ⟨-1, -3⟩, ⟨-1, -2⟩, ⟨-1, -1⟩, ⟨-1, 0⟩, ⟨-1, 1⟩, ⟨-1, 2⟩, ⟨-1, 3⟩, ⟨0, -4⟩, ⟨0, -3⟩, ⟨0, -2⟩, ⟨0, -1⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 3⟩, ⟨0, 4⟩, ⟨1, -4⟩, ⟨1, -3⟩, ⟨1, -2⟩, ⟨1, -1⟩, ⟨1, 0⟩, ⟨1, 1⟩, ⟨1, 2⟩, ⟨1, 3⟩, ⟨1, 4⟩, ⟨2, -3⟩, ⟨2, -2⟩, ⟨2, -1⟩, ⟨2, 0⟩, ⟨2, 1⟩, ⟨2, 2⟩, ⟨2, 3⟩, ⟨3, -2⟩, ⟨3, -1⟩, ⟨3, 0⟩, ⟨3, 1⟩, ⟨3, 2⟩, ⟨4, -1⟩, ⟨4, 0⟩, ⟨4, 1⟩, ⟨5, 0⟩]
def tile50_norm : List GaussInt := [⟨0, 0⟩, ⟨-1, 0⟩, ⟨0, -1⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨-1, -1⟩, ⟨-1, 1⟩, ⟨1, -1⟩, ⟨1, 1⟩, ⟨-2, 0⟩, ⟨0, -2⟩, ⟨0, 2⟩, ⟨2, 0⟩, ⟨-2, -1⟩, ⟨-2, 1⟩, ⟨-1, -2⟩, ⟨-1, 2⟩, ⟨1, -2⟩, ⟨1, 2⟩, ⟨2, -1⟩, ⟨2, 1⟩, ⟨-2, -2⟩, ⟨-2, 2⟩, ⟨2, -2⟩, ⟨2, 2⟩, ⟨-3, 0⟩, ⟨0, -3⟩, ⟨0, 3⟩, ⟨3, 0⟩, ⟨-3, -1⟩, ⟨-3, 1⟩, ⟨-1, -3⟩, ⟨-1, 3⟩, ⟨1, -3⟩, ⟨1, 3⟩, ⟨3, -1⟩, ⟨3, 1⟩, ⟨2, -3⟩, ⟨2, 3⟩, ⟨3, -2⟩, ⟨3, 2⟩, ⟨-4, 0⟩, ⟨0, -4⟩, ⟨0, 4⟩, ⟨4, 0⟩, ⟨1, -4⟩, ⟨1, 4⟩, ⟨4, -1⟩, ⟨4, 1⟩, ⟨5, 0⟩]
def ps50 : List GaussInt := [⟨1, 1⟩, ⟨1, 2⟩, ⟨2, 1⟩]

private lemma ps50_primes_spec : ∀ π ∈ ps50, isGaussPrimaryPrime π ∧ π ∣ (⟨-5, 5⟩ : GaussInt) := by
  have h5 := gauss_five_way_law1_single_carrier_lock.2.2.2.2; intro π hπ; simp only [ps50, List.mem_cons, List.not_mem_nil, or_false] at hπ
  have hpr : isGaussPrimaryPrime π := by
    have hmem : π ∈ ({x : GaussInt | isGaussPrimaryPrime x} : Set GaussInt) := by
      rw [← h5]; rcases hπ with rfl | rfl | rfl
      · exact ⟨⟨by norm_num, by norm_num⟩, Or.inl rfl⟩
      · exact ⟨⟨by norm_num, by norm_num⟩, Or.inr (Or.inr ⟨5, by norm_num, by norm_num, by norm_num [gaussNormSq]⟩)⟩
      · exact ⟨⟨by norm_num, by norm_num⟩, Or.inr (Or.inr ⟨5, by norm_num, by norm_num, by norm_num [gaussNormSq]⟩)⟩
    exact hmem
  refine ⟨hpr, ?_⟩; rcases hπ with rfl | rfl | rfl
  · exact ⟨⟨0, 5⟩, by ext <;> simp⟩
  · exact ⟨⟨1, 3⟩, by ext <;> simp⟩
  · exact ⟨⟨-1, 3⟩, by ext <;> simp⟩

theorem coprimeByPrimes_ps50_iff_gaussCoprime (z : GaussInt) : coprimeByPrimes ps50 z = true ↔ GaussCoprime z ⟨-5, 5⟩ := by
  have hfac50 : (⟨-5, 5⟩ : GaussInt) = ⟨1, 1⟩ * ⟨1, 2⟩ * ⟨2, 1⟩ := by ext <;> simp
  have h55_ne : (⟨-5, 5⟩ : GaussInt) ≠ 0 := by intro h; have := congrArg GaussInt.re h; norm_num at this
  constructor
  · intro hcp δ hδz hδ55; by_contra hns; have hδ_ne : δ ≠ 0 := fun h0 => h55_ne (by rw [h0, zero_dvd_iff] at hδ55; exact hδ55)
    obtain ⟨π, hπ, hπδ, _⟩ := exists_gaussPrimaryPrime_dvd (Int.add_one_le_of_lt (lt_of_le_of_ne ((gaussNormSq_pos_iff δ).mpr hδ_ne) (Ne.symm hns)))
    have hπz := dvd_trans hπδ hδz; have hπ55 := dvd_trans hπδ hδ55; rw [hfac50] at hπ55
    have hmem : π ∈ ps50 := by
      rcases gaussPrimaryPrime_dvd_mul hπ hπ55 with h12 | h21
      · rcases gaussPrimaryPrime_dvd_mul hπ h12 with h11 | h12p
        · exact ((ps50_primes_spec ⟨1, 1⟩ List.mem_cons_self).1.2.2 π hπ.1 hπ.2.1 h11) ▸ List.mem_cons_self
        · exact ((ps50_primes_spec ⟨1, 2⟩ (by simp [ps50])).1.2.2 π hπ.1 hπ.2.1 h12p) ▸ (by simp [ps50])
      · exact ((ps50_primes_spec ⟨2, 1⟩ (by simp [ps50])).1.2.2 π hπ.1 hπ.2.1 h21) ▸ (by simp [ps50])
    unfold coprimeByPrimes at hcp; rw [List.all_eq_true] at hcp; have hbp : bPulseGauss π z = 0 := by simpa using hcp π hmem
    linarith [(bPulseGauss_eq_one_iff_dvd ((gaussNormSq_pos_iff π).mp (by linarith [hπ.2.1]))).mpr hπz]
  · intro hcop; unfold coprimeByPrimes; rw [List.all_eq_true]; intro π hπ; obtain ⟨hπ_pr, hπ55⟩ := ps50_primes_spec π hπ
    have hnd : ¬ (π ∣ z) := fun hd => by linarith [hcop π hd hπ55, hπ_pr.2.1]
    simp [(bPulseGauss_eq_zero_iff_not_dvd ((gaussNormSq_pos_iff π).mp (by linarith [hπ_pr.2.1]))).mpr hnd]

theorem toroidal_mur_50_slot_reim_vs_norm_comparison :
    let V : GaussInt := gaussAnchorDouble ⟨0, 5⟩
    V = ⟨-5, 5⟩ ∧ tile50_reim.toFinset = voronoiTileFinset V ∧ tile50_norm.toFinset = voronoiTileFinset V ∧
    tile50_reim.Pairwise gaussReImLt ∧ tile50_norm.Pairwise gaussLexLt ∧
    toroidalMUREnergy 50 ps50 ⟨0, 0⟩ tile50_reim = 240 ∧ toroidalMUREnergy 50 ps50 ⟨0, 0⟩ tile50_norm = 568 ∧
    toroidalMUREnergy 50 ps50 ⟨0, 0⟩ tile50_reim < toroidalMUREnergy 50 ps50 ⟨0, 0⟩ tile50_norm ∧
    toroidalMUREnergy 50 ps50 ⟨1, 2⟩ tile50_reim = 264 ∧ toroidalMUREnergy 50 ps50 ⟨1, 2⟩ tile50_norm = 362 ∧
    toroidalMUREnergy 50 ps50 ⟨1, 2⟩ tile50_reim < toroidalMUREnergy 50 ps50 ⟨1, 2⟩ tile50_norm ∧
    toroidalMUREnergy 50 ps50 ⟨2, 1⟩ tile50_reim = 266 ∧ toroidalMUREnergy 50 ps50 ⟨2, 1⟩ tile50_norm = 356 ∧
    toroidalMUREnergy 50 ps50 ⟨1, 0⟩ tile50_reim = 504 ∧ toroidalMUREnergy 50 ps50 ⟨1, 0⟩ tile50_norm = 568 := by
  have hV_eq : gaussAnchorDouble ⟨0, 5⟩ = ⟨-5, 5⟩ := by unfold gaussAnchorDouble; ext <;> simp
  have hV_ne : (⟨-5, 5⟩ : GaussInt) ≠ 0 := by intro h0; have := congrArg GaussInt.re h0; norm_num at this
  have hreim_pw : tile50_reim.Pairwise gaussReImLt :=
    pairwise_of_chain_bool (R := gaussReImLt) (fun _ _ _ h1 h2 => gaussReImLt_trans h1 h2) gaussReImLtBool (fun _ _ h => gaussReImLtBool_eq_true h) tile50_reim isStrictlySortedReIm rfl (fun _ => rfl) (fun _ _ _ => rfl) rfl
  have hnorm_pw : tile50_norm.Pairwise gaussLexLt :=
    pairwise_of_chain_bool (R := gaussLexLt) (fun _ _ _ h1 h2 => gaussLexLt_trans h1 h2) gaussLexLtBool (fun _ _ h => gaussLexLtBool_eq_true h) tile50_norm isStrictlySortedLex rfl (fun _ => rfl) (fun _ _ _ => rfl) rfl
  have hreim_ne : tile50_reim.Pairwise (· ≠ ·) := hreim_pw.imp fun {a b} h heq => by subst heq; exact Or.elim h (fun h1 => lt_irrefl _ h1) (fun h2 => lt_irrefl _ h2.2)
  have hnorm_ne : tile50_norm.Pairwise (· ≠ ·) := hnorm_pw.imp fun {a b} h heq => by subst heq; exact Or.elim h (fun h1 => lt_irrefl _ h1) (fun h2 => Or.elim h2.2 (fun h3 => lt_irrefl _ h3) (fun h4 => lt_irrefl _ h4.2))
  have hreim_fin : tile50_reim.toFinset = voronoiTileFinset ⟨-5, 5⟩ := toFinset_eq_voronoiTileFinset_of_sorted hV_ne tile50_reim rfl hreim_ne rfl
  have hnorm_fin : tile50_norm.toFinset = voronoiTileFinset ⟨-5, 5⟩ := toFinset_eq_voronoiTileFinset_of_sorted hV_ne tile50_norm rfl hnorm_ne rfl
  have he0_r : toroidalMUREnergy 50 ps50 ⟨0, 0⟩ tile50_reim = 240 := rfl
  have he0_n : toroidalMUREnergy 50 ps50 ⟨0, 0⟩ tile50_norm = 568 := rfl
  have he12_r : toroidalMUREnergy 50 ps50 ⟨1, 2⟩ tile50_reim = 264 := rfl
  have he12_n : toroidalMUREnergy 50 ps50 ⟨1, 2⟩ tile50_norm = 362 := rfl
  rw [hV_eq]; exact ⟨rfl, hreim_fin, hnorm_fin, hreim_pw, hnorm_pw, he0_r, he0_n, by rw [he0_r, he0_n]; norm_num, he12_r, he12_n, by rw [he12_r, he12_n]; norm_num, rfl, rfl, rfl, rfl⟩

end

end ExactFlickerTheorem.RiemannHypothesis.Research.BilateralBurauMUREnergyBridge
