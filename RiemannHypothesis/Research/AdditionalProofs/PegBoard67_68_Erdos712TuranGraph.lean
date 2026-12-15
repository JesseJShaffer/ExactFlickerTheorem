import Mathlib.Topology.Instances.Real.Lemmas

set_option autoImplicit false

/-!
# Peg Board Points #67–#68 — Erdős Problem 712 (Turán's Theorem for Graphs)

Unconditional Lean 4.36 proofs of two unclaimed variants from
`FormalConjectures/ErdosProblems/712.lean`:

1. `Erdos712.erdos_712.variants.graph_case`:
   `∀ (k : ℕ), 2 ≤ k → Tendsto (fun n : ℕ ↦ (Hypergraph.cliqueExtremalNumber n 2 k : ℝ) / n.choose 2) atTop (𝓝 (1 - 1 / ((k : ℝ) - 1)))`
2. `Erdos712.erdos_712.variants.graph_case_div_sq`:
   `∀ (k : ℕ), 2 ≤ k → Tendsto (fun n : ℕ ↦ (Hypergraph.cliqueExtremalNumber n 2 k : ℝ) / (n : ℝ) ^ 2) atTop (𝓝 ((1 / 2) * (1 - 1 / ((k : ℝ) - 1))))`

The hypergraph extremal definitions (`Finset.ContainsCompleteHypergraph`,
`Hypergraph.extremalNumber`, `Hypergraph.cliqueExtremalNumber`) are inlined verbatim from
`FormalConjecturesForMathlib/Combinatorics/Hypergraph/Finite.lean`.
-/

namespace Finset

variable {V : Type*} [DecidableEq V]

/-- A copy of the complete `r`-uniform hypergraph on `k` vertices. -/
def ContainsCompleteHypergraph (H : Finset (Finset V)) (r k : ℕ) : Prop :=
  ∃ S : Finset V, S.card = k ∧ S.powersetCard r ⊆ H

end Finset

namespace Hypergraph

open scoped Classical in
/-- Maximum number of edges among `r`-uniform families satisfying `P` on `n` labeled vertices.
The value is zero if no family is admissible. -/
noncomputable def extremalNumber (n r : ℕ) (P : Finset (Finset (Fin n)) → Prop) : ℕ :=
  (((Finset.univ : Finset (Fin n)).powersetCard r).powerset.filter P).sup Finset.card

/-- The extremal number forbidding a complete uniform hypergraph. -/
noncomputable def cliqueExtremalNumber (n r k : ℕ) : ℕ :=
  extremalNumber n r fun H ↦ ¬ H.ContainsCompleteHypergraph r k

end Hypergraph

namespace Erdos712

open Filter
open scoped Topology

section Helpers

private lemma pair_mem_eq_doubleton {α : Type*} [DecidableEq α] {e : Finset α} {v : α}
    (hcard : e.card = 2) (hv : v ∈ e) : ∃ u : α, u ≠ v ∧ e = {v, u} := by
  have her : (e.erase v).card = 1 := by
    rw [Finset.card_erase_of_mem hv, hcard]
  obtain ⟨u, hu⟩ := Finset.card_eq_one.mp her
  have huv : u ≠ v := by
    intro h
    subst h
    have : u ∈ e.erase u := by rw [hu]; exact Finset.mem_singleton_self u
    exact (Finset.notMem_erase u e) this
  refine ⟨u, huv, ?_⟩
  rw [← Finset.insert_erase hv, hu]

private lemma turan_nat_upper :
    ∀ m : ℕ, ∀ {α : Type*} [DecidableEq α] (V : Finset α) (H : Finset (Finset α)),
      H ⊆ V.powersetCard 2 →
      ¬ H.ContainsCompleteHypergraph 2 (m + 2) →
      2 * (m + 1) * H.card ≤ m * V.card ^ 2 := by
  intro m
  induction m with
  | zero =>
    intro α _ V H hH hfree
    have hempty : H = ∅ := by
      refine Finset.eq_empty_iff_forall_notMem.mpr fun e he => ?_
      have hcard : e.card = 2 := (Finset.mem_powersetCard.mp (hH he)).2
      refine hfree ⟨e, hcard, ?_⟩
      intro f hf
      have hfsub : f ⊆ e := (Finset.mem_powersetCard.mp hf).1
      have hfcard : f.card = 2 := (Finset.mem_powersetCard.mp hf).2
      have hfeq : f = e := Finset.eq_of_subset_of_card_le hfsub (by linarith)
      rwa [hfeq]
    rw [hempty]
    simp
  | succ m ih =>
    intro α _ V H hH hfree
    by_cases hV : V = ∅
    · subst hV
      have hempty : H = ∅ := by
        refine Finset.eq_empty_iff_forall_notMem.mpr fun e he => ?_
        have hsub : e ⊆ ∅ := (Finset.mem_powersetCard.mp (hH he)).1
        have hcard : e.card = 2 := (Finset.mem_powersetCard.mp (hH he)).2
        rw [Finset.subset_empty.mp hsub] at hcard
        simp at hcard
      rw [hempty]
      simp
    · have hVne : V.Nonempty := Finset.nonempty_iff_ne_empty.mpr hV
      let deg : α → ℕ := fun w => (H.filter (fun e => w ∈ e)).card
      obtain ⟨v, hvV, hvmax⟩ := Finset.exists_max_image V deg hVne
      set d : ℕ := deg v
      set N : Finset α := V.filter (fun u => ({v, u} : Finset α) ∈ H)
      have hv_not_mem_N : v ∉ N := by
        intro hvN
        have hvv : ({v, v} : Finset α) ∈ H := (Finset.mem_filter.mp hvN).2
        have hcard : ({v, v} : Finset α).card = 2 := (Finset.mem_powersetCard.mp (hH hvv)).2
        have h1 : ({v, v} : Finset α).card = 1 := by simp
        linarith
      have hN_sub : N ⊆ V := Finset.filter_subset _ _
      have hN_card : N.card = d := by
        let φ : α → Finset α := fun u => {v, u}
        have hinj : Set.InjOn φ (N : Set α) := by
          intro u₁ hu₁ u₂ hu₂ hEq
          have hu₁_ne : u₁ ≠ v := fun h => hv_not_mem_N (h ▸ hu₁)
          have hmem : u₁ ∈ ({v, u₂} : Finset α) := by
            change ({v, u₁} : Finset α) = {v, u₂} at hEq
            rw [← hEq]
            simp
          rcases Finset.mem_insert.mp hmem with h1 | h2
          · exact (hu₁_ne h1).elim
          · exact Finset.mem_singleton.mp h2
        have himg : N.image φ = H.filter (fun e => v ∈ e) := by
          ext e
          simp only [Finset.mem_image, Finset.mem_filter, φ, N]
          constructor
          · rintro ⟨u, ⟨-, huH⟩, rfl⟩
            exact ⟨huH, Finset.mem_insert_self v {u}⟩
          · rintro ⟨heH, hve⟩
            have hesub : e ⊆ V := (Finset.mem_powersetCard.mp (hH heH)).1
            have hecard : e.card = 2 := (Finset.mem_powersetCard.mp (hH heH)).2
            obtain ⟨u, -, rfl⟩ := pair_mem_eq_doubleton hecard hve
            have huV : u ∈ V := hesub (by simp)
            exact ⟨u, ⟨huV, heH⟩, rfl⟩
        calc
          N.card = (N.image φ).card := (Finset.card_image_of_injOn hinj).symm
          _ = d := by rw [himg]
      set H_in : Finset (Finset α) := H.filter (fun e => e ⊆ N)
      set H_out : Finset (Finset α) := H.filter (fun e => ¬ e ⊆ N)
      have hH_split : H.card = H_in.card + H_out.card :=
        (Finset.card_filter_add_card_filter_not (s := H) (p := fun e => e ⊆ N)).symm
      have hH_in_sub : H_in ⊆ N.powersetCard 2 := by
        intro e he
        have heH : e ∈ H := (Finset.mem_filter.mp he).1
        have heN : e ⊆ N := (Finset.mem_filter.mp he).2
        have hecard : e.card = 2 := (Finset.mem_powersetCard.mp (hH heH)).2
        exact Finset.mem_powersetCard.mpr ⟨heN, hecard⟩
      have hH_in_free : ¬ H_in.ContainsCompleteHypergraph 2 (m + 2) := by
        rintro ⟨S, hScard, hSpow⟩
        have hS_sub_N : S ⊆ N := by
          intro x hxS
          have her : (S.erase x).card = m + 1 := by
            rw [Finset.card_erase_of_mem hxS, hScard]
            rfl
          have hne : (S.erase x).Nonempty := Finset.card_pos.mp (by linarith)
          obtain ⟨y, hy⟩ := hne
          have hyx : y ≠ x := (Finset.mem_erase.mp hy).1
          have hyS : y ∈ S := (Finset.mem_erase.mp hy).2
          have hpair : ({x, y} : Finset α) ∈ S.powersetCard 2 := by
            refine Finset.mem_powersetCard.mpr ⟨?_, Finset.card_pair hyx.symm⟩
            intro z hz
            rcases Finset.mem_insert.mp hz with rfl | hz'
            · exact hxS
            · exact (Finset.mem_singleton.mp hz') ▸ hyS
          have hin : ({x, y} : Finset α) ∈ H_in := hSpow hpair
          exact (Finset.mem_filter.mp hin).2 (Finset.mem_insert_self x {y})
        have hv_not_S : v ∉ S := fun hvS => hv_not_mem_N (hS_sub_N hvS)
        refine hfree ⟨insert v S, ?_, ?_⟩
        · rw [Finset.card_insert_of_notMem hv_not_S, hScard]
        · intro e he
          have hesub : e ⊆ insert v S := (Finset.mem_powersetCard.mp he).1
          have hecard : e.card = 2 := (Finset.mem_powersetCard.mp he).2
          by_cases hve : v ∈ e
          · obtain ⟨u, huv, rfl⟩ := pair_mem_eq_doubleton hecard hve
            have hu_in : u ∈ insert v S := hesub (by simp)
            have huS : u ∈ S := (Finset.mem_insert.mp hu_in).resolve_left huv
            exact (Finset.mem_filter.mp (hS_sub_N huS)).2
          · have heS : e ⊆ S := by
              intro z hz
              have hz' : z ∈ insert v S := hesub hz
              exact (Finset.mem_insert.mp hz').resolve_left (fun h => hve (h ▸ hz))
            have hepow : e ∈ S.powersetCard 2 := Finset.mem_powersetCard.mpr ⟨heS, hecard⟩
            exact (Finset.mem_filter.mp (hSpow hepow)).1
      have h_in_bound : 2 * (m + 1) * H_in.card ≤ m * d ^ 2 := by
        have h := ih N H_in hH_in_sub hH_in_free
        rwa [hN_card] at h
      have h_out_sub : H_out ⊆ (V \ N).biUnion (fun w => H.filter (fun e => w ∈ e)) := by
        intro e he
        have heH : e ∈ H := (Finset.mem_filter.mp he).1
        have henotN : ¬ e ⊆ N := (Finset.mem_filter.mp he).2
        have heV : e ⊆ V := (Finset.mem_powersetCard.mp (hH heH)).1
        rw [Finset.not_subset] at henotN
        obtain ⟨w, hwe, hwnotN⟩ := henotN
        exact Finset.mem_biUnion.mpr
          ⟨w, Finset.mem_sdiff.mpr ⟨heV hwe, hwnotN⟩, Finset.mem_filter.mpr ⟨heH, hwe⟩⟩
      have h_out_bound : H_out.card ≤ (V.card - d) * d := by
        have h1 : H_out.card ≤ ∑ w ∈ V \ N, deg w :=
          le_trans (Finset.card_le_card h_out_sub) Finset.card_biUnion_le
        have h2 : ∑ w ∈ V \ N, deg w ≤ ∑ _w ∈ V \ N, d := by
          refine Finset.sum_le_sum fun w hw => ?_
          exact hvmax w (Finset.mem_sdiff.mp hw).1
        have h3 : ∑ _w ∈ V \ N, d = (V \ N).card * d := by
          rw [Finset.sum_const, smul_eq_mul]
        have h4 : (V \ N).card = V.card - d := by
          rw [Finset.card_sdiff_of_subset hN_sub, hN_card]
        rw [h4] at h3
        linarith
      have hd_le : d ≤ V.card := by
        rw [← hN_card]
        exact Finset.card_le_card hN_sub
      -- Complete the square in ℤ to conclude `2 * (m + 2) * H.card ≤ (m + 1) * V.card ^ 2`.
      have hZ_in : (2 * ((m : ℤ) + 1)) * (H_in.card : ℤ) ≤ (m : ℤ) * (d : ℤ) ^ 2 := by
        exact_mod_cast h_in_bound
      have hZ_out : (H_out.card : ℤ) ≤ ((V.card : ℤ) - (d : ℤ)) * (d : ℤ) := by
        have hcast : ((V.card - d : ℕ) : ℤ) = (V.card : ℤ) - (d : ℤ) :=
          Nat.cast_sub hd_le
        have hcast' : (H_out.card : ℤ) ≤ ((V.card - d : ℕ) : ℤ) * (d : ℤ) := by
          exact_mod_cast h_out_bound
        rwa [hcast] at hcast'
      have hZ_split : (H.card : ℤ) = (H_in.card : ℤ) + (H_out.card : ℤ) := by
        exact_mod_cast hH_split
      have hsq : 0 ≤ (((m : ℤ) + 2) * (d : ℤ) - ((m : ℤ) + 1) * (V.card : ℤ)) ^ 2 := sq_nonneg _
      have hZ_mul :
          ((m : ℤ) + 1) * (2 * ((m : ℤ) + 2) * (H.card : ℤ)) ≤
            ((m : ℤ) + 1) * (((m : ℤ) + 1) * (V.card : ℤ) ^ 2) := by
        have hm1 : (0 : ℤ) ≤ (m : ℤ) + 1 := by positivity
        have hm2 : (0 : ℤ) ≤ (m : ℤ) + 2 := by positivity
        have h1 :
            ((m : ℤ) + 2) * (2 * ((m : ℤ) + 1) * (H_in.card : ℤ)) ≤
              ((m : ℤ) + 2) * ((m : ℤ) * (d : ℤ) ^ 2) :=
          mul_le_mul_of_nonneg_left hZ_in hm2
        have h2 :
            2 * ((m : ℤ) + 1) * ((m : ℤ) + 2) * (H_out.card : ℤ) ≤
              2 * ((m : ℤ) + 1) * ((m : ℤ) + 2) * (((V.card : ℤ) - (d : ℤ)) * (d : ℤ)) :=
          mul_le_mul_of_nonneg_left hZ_out (by positivity)
        have hident :
            ((m : ℤ) + 2) * ((m : ℤ) * (d : ℤ) ^ 2) +
              2 * ((m : ℤ) + 1) * ((m : ℤ) + 2) * (((V.card : ℤ) - (d : ℤ)) * (d : ℤ)) =
            ((m : ℤ) + 1) * (((m : ℤ) + 1) * (V.card : ℤ) ^ 2) -
              (((m : ℤ) + 2) * (d : ℤ) - ((m : ℤ) + 1) * (V.card : ℤ)) ^ 2 := by
          ring
        have hcomb :
            ((m : ℤ) + 1) * (2 * ((m : ℤ) + 2) * (H.card : ℤ)) =
              ((m : ℤ) + 2) * (2 * ((m : ℤ) + 1) * (H_in.card : ℤ)) +
                2 * ((m : ℤ) + 1) * ((m : ℤ) + 2) * (H_out.card : ℤ) := by
          rw [hZ_split]
          ring
        linarith
      have hZ_final : 2 * ((m : ℤ) + 2) * (H.card : ℤ) ≤ ((m : ℤ) + 1) * (V.card : ℤ) ^ 2 :=
        le_of_mul_le_mul_left hZ_mul (by positivity : (0 : ℤ) < (m : ℤ) + 1)
      exact_mod_cast hZ_final

open scoped Classical in
private lemma mul_extremalNumber_le {n r c B : ℕ} {P : Finset (Finset (Fin n)) → Prop}
    (h : ∀ H, H ⊆ (Finset.univ : Finset (Fin n)).powersetCard r → P H → c * H.card ≤ B) :
    c * Hypergraph.extremalNumber n r P ≤ B := by
  unfold Hypergraph.extremalNumber
  set S := ((Finset.univ : Finset (Fin n)).powersetCard r).powerset.filter P
  by_cases hS : S.Nonempty
  · obtain ⟨H₀, hH₀, hmax⟩ := Finset.exists_mem_eq_sup S hS Finset.card
    rw [hmax]
    have hmem := Finset.mem_filter.mp hH₀
    exact h H₀ (Finset.mem_powerset.mp hmem.1) hmem.2
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS]
    simp

open scoped Classical in
private lemma card_le_extremalNumber {n r : ℕ} {P : Finset (Finset (Fin n)) → Prop}
    {H : Finset (Finset (Fin n))} (hsub : H ⊆ (Finset.univ : Finset (Fin n)).powersetCard r)
    (hP : P H) : H.card ≤ Hypergraph.extremalNumber n r P := by
  unfold Hypergraph.extremalNumber
  exact Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsub, hP⟩)

private lemma cliqueExtremalNumber_upper (n m : ℕ) :
    2 * (m + 1) * Hypergraph.cliqueExtremalNumber n 2 (m + 2) ≤ m * n ^ 2 := by
  refine mul_extremalNumber_le fun H hsub hfree => ?_
  have hbound := turan_nat_upper m (Finset.univ : Finset (Fin n)) H hsub hfree
  rwa [Finset.card_univ, Fintype.card_fin] at hbound

private def turanGraph (n m : ℕ) : Finset (Finset (Fin n)) :=
  ((Finset.univ : Finset (Fin n)).powersetCard 2).filter
    (fun e => ∀ i ∈ e, ∀ j ∈ e, i ≠ j → i.val % (m + 1) ≠ j.val % (m + 1))

private lemma turanGraph_free (n m : ℕ) :
    ¬ (turanGraph n m).ContainsCompleteHypergraph 2 (m + 2) := by
  rintro ⟨S, hScard, hSpow⟩
  let f : Fin n → Fin (m + 1) := fun i => ⟨i.val % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩
  have hlt : (Finset.univ : Finset (Fin (m + 1))).card < S.card := by
    rw [Finset.card_univ, Fintype.card_fin, hScard]
    exact Nat.lt_succ_self (m + 1)
  obtain ⟨i, hiS, j, hjS, hij, hfeq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hlt (fun x _ => Finset.mem_univ (f x))
  have hmod : i.val % (m + 1) = j.val % (m + 1) := congrArg Fin.val hfeq
  have hpair : ({i, j} : Finset (Fin n)) ∈ S.powersetCard 2 := by
    refine Finset.mem_powersetCard.mpr ⟨?_, Finset.card_pair hij⟩
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz'
    · exact hiS
    · exact (Finset.mem_singleton.mp hz') ▸ hjS
  have hmem : ({i, j} : Finset (Fin n)) ∈ turanGraph n m := hSpow hpair
  exact (Finset.mem_filter.mp hmem).2 i (by simp) j (by simp) hij hmod

private lemma two_mul_choose_two (c : ℕ) : 2 * c.choose 2 + c = c ^ 2 := by
  induction c with
  | zero => simp
  | succ c ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right]
    linarith [show (c + 1) ^ 2 = c ^ 2 + 2 * c + 1 by ring]

private lemma choose_two_mul_two_le (c : ℕ) : 2 * c.choose 2 ≤ c * (c - 1) := by
  cases c with
  | zero => simp
  | succ c =>
    have h := two_mul_choose_two (c + 1)
    have h1 : (c + 1) ^ 2 = (c + 1) * c + (c + 1) := by ring
    have h2 : c + 1 - 1 = c := Nat.add_sub_cancel c 1
    rw [h2]
    linarith

private lemma turanGraph_card_lower (n m : ℕ) :
    m * n ^ 2 ≤ 2 * (m + 1) * (turanGraph n m).card + 2 * (m + 1) * n := by
  set U : Finset (Finset (Fin n)) := (Finset.univ : Finset (Fin n)).powersetCard 2
  set B : Finset (Finset (Fin n)) :=
    U.filter (fun e => ¬ (∀ i ∈ e, ∀ j ∈ e, i ≠ j → i.val % (m + 1) ≠ j.val % (m + 1)))
  have hsplit : (turanGraph n m).card + B.card = n.choose 2 := by
    have h1 := Finset.card_filter_add_card_filter_not (s := U)
      (p := fun e => ∀ i ∈ e, ∀ j ∈ e, i ≠ j → i.val % (m + 1) ≠ j.val % (m + 1))
    have hU : U.card = n.choose 2 := by
      simp [U]
    rw [hU] at h1
    exact h1
  let C : ℕ → Finset (Fin n) := fun r => Finset.univ.filter (fun i : Fin n => i.val % (m + 1) = r)
  have hB_sub : B ⊆ (Finset.range (m + 1)).biUnion (fun r => (C r).powersetCard 2) := by
    intro e he
    have heU : e ∈ U := (Finset.mem_filter.mp he).1
    have hnot : ¬ (∀ i ∈ e, ∀ j ∈ e, i ≠ j → i.val % (m + 1) ≠ j.val % (m + 1)) :=
      (Finset.mem_filter.mp he).2
    push Not at hnot
    obtain ⟨i, hi, j, hj, hij, hmod⟩ := hnot
    have hecard : e.card = 2 := (Finset.mem_powersetCard.mp heU).2
    have heeq : e = {i, j} := by
      refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
      · intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz'
        · exact hi
        · exact (Finset.mem_singleton.mp hz') ▸ hj
      · rw [Finset.card_pair hij, hecard]
    refine Finset.mem_biUnion.mpr ⟨i.val % (m + 1),
      Finset.mem_range.mpr (Nat.mod_lt _ (Nat.succ_pos m)), ?_⟩
    refine Finset.mem_powersetCard.mpr ⟨?_, hecard⟩
    intro z hz
    rw [heeq] at hz
    rcases Finset.mem_insert.mp hz with rfl | hz'
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
    · rw [Finset.mem_singleton.mp hz']
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmod.symm⟩
  have hC_card : ∀ r : ℕ, (C r).card ≤ n / (m + 1) + 1 := by
    intro r
    have hinj : Set.InjOn (fun i : Fin n => i.val / (m + 1)) (C r : Set (Fin n)) := by
      intro a ha b hb hab
      dsimp only at hab
      have ha' : a.val % (m + 1) = r := (Finset.mem_filter.mp ha).2
      have hb' : b.val % (m + 1) = r := (Finset.mem_filter.mp hb).2
      apply Fin.ext
      calc
        a.val = (m + 1) * (a.val / (m + 1)) + a.val % (m + 1) := (Nat.div_add_mod _ _).symm
        _ = (m + 1) * (b.val / (m + 1)) + b.val % (m + 1) := by rw [hab, ha', hb']
        _ = b.val := Nat.div_add_mod _ _
    have hmap : (C r).image (fun i : Fin n => i.val / (m + 1)) ⊆ Finset.range (n / (m + 1) + 1) := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨i, -, rfl⟩
      rw [Finset.mem_range]
      exact Nat.lt_succ_of_le (Nat.div_le_div_right (le_of_lt i.isLt))
    calc
      (C r).card = ((C r).image (fun i : Fin n => i.val / (m + 1))).card :=
        (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.range (n / (m + 1) + 1)).card := Finset.card_le_card hmap
      _ = n / (m + 1) + 1 := Finset.card_range _
  set q : ℕ := n / (m + 1)
  have hB_le : B.card ≤ ∑ r ∈ Finset.range (m + 1), (C r).card.choose 2 := by
    calc
      B.card ≤ ((Finset.range (m + 1)).biUnion (fun r => (C r).powersetCard 2)).card :=
        Finset.card_le_card hB_sub
      _ ≤ ∑ r ∈ Finset.range (m + 1), ((C r).powersetCard 2).card := Finset.card_biUnion_le
      _ = ∑ r ∈ Finset.range (m + 1), (C r).card.choose 2 := by
        refine Finset.sum_congr rfl fun r _ => Finset.card_powersetCard 2 (C r)
  have h2B : 2 * B.card ≤ (m + 1) * ((q + 1) * q) := by
    have h1 : 2 * B.card ≤ ∑ r ∈ Finset.range (m + 1), 2 * (C r).card.choose 2 := by
      rw [← Finset.mul_sum]
      exact Nat.mul_le_mul_left 2 hB_le
    have h2 :
        ∑ r ∈ Finset.range (m + 1), 2 * (C r).card.choose 2 ≤
          ∑ _r ∈ Finset.range (m + 1), (q + 1) * q := by
      refine Finset.sum_le_sum fun r _ => ?_
      have hc := hC_card r
      have hcm1 : (C r).card - 1 ≤ q := by
        have := Nat.sub_le_sub_right hc 1
        simpa using this
      exact le_trans (choose_two_mul_two_le (C r).card) (Nat.mul_le_mul hc hcm1)
    have h3 : ∑ _r ∈ Finset.range (m + 1), (q + 1) * q = (m + 1) * ((q + 1) * q) := by
      rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
    linarith
  have hmq : (m + 1) * q ≤ n := Nat.mul_div_le n (m + 1)
  have h2mB : 2 * (m + 1) * B.card ≤ n ^ 2 + (m + 1) * n := by
    have h1 : 2 * (m + 1) * B.card = (m + 1) * (2 * B.card) := by ring
    have h2 : (m + 1) * (2 * B.card) ≤ (m + 1) * ((m + 1) * ((q + 1) * q)) :=
      Nat.mul_le_mul_left (m + 1) h2B
    have h3 : (m + 1) * ((m + 1) * ((q + 1) * q)) = ((m + 1) * q) * ((m + 1) * q + (m + 1)) := by
      ring
    have h4 : ((m + 1) * q) * ((m + 1) * q + (m + 1)) ≤ n * (n + (m + 1)) :=
      Nat.mul_le_mul hmq (Nat.add_le_add_right hmq (m + 1))
    have h5 : n * (n + (m + 1)) = n ^ 2 + (m + 1) * n := by ring
    linarith
  have hchoose := two_mul_choose_two n
  have hmul : 2 * (m + 1) * (turanGraph n m).card + 2 * (m + 1) * B.card =
      (m + 1) * (2 * n.choose 2) := by
    have := congrArg (fun x => 2 * (m + 1) * x) hsplit
    linarith
  have hsq_eq : (m + 1) * (2 * n.choose 2) + (m + 1) * n = (m + 1) * n ^ 2 := by
    have := congrArg (fun x => (m + 1) * x) hchoose
    linarith
  have hmn : (m + 1) * n ^ 2 = m * n ^ 2 + n ^ 2 := by ring
  linarith

private lemma cliqueExtremalNumber_lower (n m : ℕ) :
    m * n ^ 2 ≤ 2 * (m + 1) * Hypergraph.cliqueExtremalNumber n 2 (m + 2) + 2 * (m + 1) * n := by
  have hge : (turanGraph n m).card ≤ Hypergraph.cliqueExtremalNumber n 2 (m + 2) :=
    card_le_extremalNumber (Finset.filter_subset _ _) (turanGraph_free n m)
  have hlow := turanGraph_card_lower n m
  have hmul : 2 * (m + 1) * (turanGraph n m).card ≤
      2 * (m + 1) * Hypergraph.cliqueExtremalNumber n 2 (m + 2) :=
    Nat.mul_le_mul_left (2 * (m + 1)) hge
  linarith

private lemma exists_nat_inv_lt {ε : ℝ} (hε : 0 < ε) : ∃ N : ℕ, 0 < N ∧ (1 : ℝ) / (N : ℝ) < ε := by
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  refine ⟨N + 1, Nat.succ_pos N, ?_⟩
  have hpos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos N)
  rw [div_lt_iff₀ hpos]
  have h1 : 1 / ε < ((N + 1 : ℕ) : ℝ) := by
    push_cast
    linarith
  have h2 : 1 < ε * ((N + 1 : ℕ) : ℝ) := by
    have := (div_lt_iff₀ hε).mp h1
    linarith
  linarith

private lemma limit_const_eq (k : ℕ) (hk : 2 ≤ k) :
    ((k - 2 : ℕ) : ℝ) / (2 * (((k - 2 : ℕ) : ℝ) + 1)) =
      (1 / 2 : ℝ) * (1 - 1 / ((k : ℝ) - 1)) := by
  have hk2 : ((k - 2 : ℕ) : ℝ) = (k : ℝ) - 2 := Nat.cast_sub hk
  have hne : (k : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hk1 : (k : ℝ) - 2 + 1 = (k : ℝ) - 1 := by ring
  rw [hk2, hk1]
  field_simp [hne]
  ring

end Helpers

/-- With denominator $n^2$, Turán's graph limit is
$\frac12(1-1/(k-1))$. The factor $\frac12$ comes from the normalization. -/
theorem erdos_712.variants.graph_case_div_sq (k : ℕ) (hk : 2 ≤ k) :
    Tendsto (fun n : ℕ ↦ (Hypergraph.cliqueExtremalNumber n 2 k : ℝ) / (n : ℝ) ^ 2)
      atTop (𝓝 ((1 / 2) * (1 - 1 / ((k : ℝ) - 1)))) := by
  set m : ℕ := k - 2
  have hkm : m + 2 = k := Nat.sub_add_cancel hk
  rw [← limit_const_eq k hk]
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₀, hN₀_pos, hN₀⟩ := exists_nat_inv_lt hε
  refine ⟨N₀, fun n hn => ?_⟩
  have hn_pos : 0 < n := lt_of_lt_of_le hN₀_pos hn
  have hn_rpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hm1_rpos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hden_pos : (0 : ℝ) < 2 * ((m : ℝ) + 1) * (n : ℝ) ^ 2 := by positivity
  have hup_nat : 2 * (m + 1) * Hypergraph.cliqueExtremalNumber n 2 k ≤ m * n ^ 2 := by
    rw [← hkm]
    exact cliqueExtremalNumber_upper n m
  have hlo_nat : m * n ^ 2 ≤ 2 * (m + 1) * Hypergraph.cliqueExtremalNumber n 2 k + 2 * (m + 1) * n := by
    rw [← hkm]
    exact cliqueExtremalNumber_lower n m
  have hup_R : (2 * ((m : ℝ) + 1)) * (Hypergraph.cliqueExtremalNumber n 2 k : ℝ) ≤
      (m : ℝ) * (n : ℝ) ^ 2 := by
    exact_mod_cast hup_nat
  have hlo_R : (m : ℝ) * (n : ℝ) ^ 2 ≤
      (2 * ((m : ℝ) + 1)) * (Hypergraph.cliqueExtremalNumber n 2 k : ℝ) +
        2 * ((m : ℝ) + 1) * (n : ℝ) := by
    exact_mod_cast hlo_nat
  have hle : (Hypergraph.cliqueExtremalNumber n 2 k : ℝ) / (n : ℝ) ^ 2 ≤
      (m : ℝ) / (2 * ((m : ℝ) + 1)) := by
    rw [div_le_div_iff₀ (sq_pos_of_pos hn_rpos) (by positivity)]
    linarith
  have hge : (m : ℝ) / (2 * ((m : ℝ) + 1)) - 1 / (n : ℝ) ≤
      (Hypergraph.cliqueExtremalNumber n 2 k : ℝ) / (n : ℝ) ^ 2 := by
    have hdiff : (m : ℝ) / (2 * ((m : ℝ) + 1)) -
        (Hypergraph.cliqueExtremalNumber n 2 k : ℝ) / (n : ℝ) ^ 2 ≤ 1 / (n : ℝ) := by
      have hne1 : (2 * ((m : ℝ) + 1)) ≠ 0 := by positivity
      have hne2 : (n : ℝ) ≠ 0 := ne_of_gt hn_rpos
      have hlhs : (m : ℝ) / (2 * ((m : ℝ) + 1)) -
          (Hypergraph.cliqueExtremalNumber n 2 k : ℝ) / (n : ℝ) ^ 2 =
          ((m : ℝ) * (n : ℝ) ^ 2 -
            2 * ((m : ℝ) + 1) * (Hypergraph.cliqueExtremalNumber n 2 k : ℝ)) /
            (2 * ((m : ℝ) + 1) * (n : ℝ) ^ 2) := by
        field_simp [hne1, hne2]
      rw [hlhs, div_le_div_iff₀ hden_pos hn_rpos]
      have hnum : (m : ℝ) * (n : ℝ) ^ 2 -
          2 * ((m : ℝ) + 1) * (Hypergraph.cliqueExtremalNumber n 2 k : ℝ) ≤
          2 * ((m : ℝ) + 1) * (n : ℝ) := by
        linarith
      have hmul := mul_le_mul_of_nonneg_right hnum (le_of_lt hn_rpos)
      linarith
    linarith
  have hinv_le : (1 : ℝ) / (n : ℝ) ≤ 1 / (N₀ : ℝ) :=
    one_div_le_one_div_of_le (Nat.cast_pos.mpr hN₀_pos) (Nat.cast_le.mpr hn)
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- Turán's theorem gives the graph case:
$\mathrm{ex}_2(n,K_k)/\binom{n}{2}\to 1-1/(k-1)$. -/
theorem erdos_712.variants.graph_case (k : ℕ) (hk : 2 ≤ k) :
    Tendsto (fun n : ℕ ↦ (Hypergraph.cliqueExtremalNumber n 2 k : ℝ) / n.choose 2)
      atTop (𝓝 (1 - 1 / ((k : ℝ) - 1))) := by
  set m : ℕ := k - 2
  have hkm : m + 2 = k := Nat.sub_add_cancel hk
  have hlim : (m : ℝ) / ((m : ℝ) + 1) = 1 - 1 / ((k : ℝ) - 1) := by
    have h := limit_const_eq k hk
    have h1 : 2 * ((m : ℝ) / (2 * ((m : ℝ) + 1))) = (m : ℝ) / ((m : ℝ) + 1) := by
      have hne : (m : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hne]
    linarith
  rw [← hlim, Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₀, hN₀_pos, hN₀⟩ := exists_nat_inv_lt (half_pos hε)
  refine ⟨N₀ + 1, fun n hn => ?_⟩
  have hn2 : 2 ≤ n := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : 0 < n := by linarith
    exact Nat.cast_pos.mpr this
  have hnm1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
    linarith
  have hchoose_R : (n.choose 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
    have hc : 2 * (n.choose 2 : ℝ) + (n : ℝ) = (n : ℝ) ^ 2 := by
      exact_mod_cast two_mul_choose_two n
    linarith
  have hchoose_pos : (0 : ℝ) < (n.choose 2 : ℝ) := by
    rw [hchoose_R]
    positivity
  have hup_nat : 2 * (m + 1) * Hypergraph.cliqueExtremalNumber n 2 k ≤ m * n ^ 2 := by
    rw [← hkm]
    exact cliqueExtremalNumber_upper n m
  have hlo_nat : m * n ^ 2 ≤ 2 * (m + 1) * Hypergraph.cliqueExtremalNumber n 2 k + 2 * (m + 1) * n := by
    rw [← hkm]
    exact cliqueExtremalNumber_lower n m
  have hup_R : (2 * ((m : ℝ) + 1)) * (Hypergraph.cliqueExtremalNumber n 2 k : ℝ) ≤
      (m : ℝ) * (n : ℝ) ^ 2 := by
    exact_mod_cast hup_nat
  have hlo_R : (m : ℝ) * (n : ℝ) ^ 2 ≤
      (2 * ((m : ℝ) + 1)) * (Hypergraph.cliqueExtremalNumber n 2 k : ℝ) +
        2 * ((m : ℝ) + 1) * (n : ℝ) := by
    exact_mod_cast hlo_nat
  have hupper : (Hypergraph.cliqueExtremalNumber n 2 k : ℝ) / (n.choose 2 : ℝ) -
      (m : ℝ) / ((m : ℝ) + 1) ≤ 1 / ((n : ℝ) - 1) := by
    have h1 : (Hypergraph.cliqueExtremalNumber n 2 k : ℝ) / (n.choose 2 : ℝ) ≤
        ((m : ℝ) / ((m : ℝ) + 1)) * ((n : ℝ) / ((n : ℝ) - 1)) := by
      rw [hchoose_R, div_le_iff₀ (by positivity)]
      have hne : (m : ℝ) + 1 ≠ 0 := by positivity
      have hne2 : (n : ℝ) - 1 ≠ 0 := ne_of_gt hnm1_pos
      have hrhs : ((m : ℝ) / ((m : ℝ) + 1)) * ((n : ℝ) / ((n : ℝ) - 1)) *
          ((n : ℝ) * ((n : ℝ) - 1) / 2) = (m : ℝ) * (n : ℝ) ^ 2 / (2 * ((m : ℝ) + 1)) := by
        field_simp [hne, hne2]
      rw [hrhs, le_div_iff₀ (by positivity)]
      linarith
    have hratio : (n : ℝ) / ((n : ℝ) - 1) = 1 + 1 / ((n : ℝ) - 1) := by
      have hne2 : (n : ℝ) - 1 ≠ 0 := ne_of_gt hnm1_pos
      field_simp [hne2]
      ring
    have hm_le_one : (m : ℝ) / ((m : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith
    have hmul_le : ((m : ℝ) / ((m : ℝ) + 1)) * (1 / ((n : ℝ) - 1)) ≤ 1 / ((n : ℝ) - 1) := by
      nlinarith [div_nonneg (by norm_num : (0 : ℝ) ≤ 1) (le_of_lt hnm1_pos)]
    rw [hratio] at h1
    linarith
  have hlower : (m : ℝ) / ((m : ℝ) + 1) -
      (Hypergraph.cliqueExtremalNumber n 2 k : ℝ) / (n.choose 2 : ℝ) ≤ 2 / (n : ℝ) := by
    have h1 : (m : ℝ) / ((m : ℝ) + 1) - 2 / (n : ℝ) ≤
        (Hypergraph.cliqueExtremalNumber n 2 k : ℝ) / ((n : ℝ) ^ 2 / 2) := by
      have hne1 : (m : ℝ) + 1 ≠ 0 := by positivity
      have hne2 : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
      rw [le_div_iff₀ (by positivity)]
      have hlhs : ((m : ℝ) / ((m : ℝ) + 1) - 2 / (n : ℝ)) * ((n : ℝ) ^ 2 / 2) =
          ((m : ℝ) * (n : ℝ) ^ 2 - 2 * ((m : ℝ) + 1) * (n : ℝ)) / (2 * ((m : ℝ) + 1)) := by
        field_simp [hne1, hne2]
      rw [hlhs, div_le_iff₀ (by positivity)]
      linarith
    have h2 : (Hypergraph.cliqueExtremalNumber n 2 k : ℝ) / ((n : ℝ) ^ 2 / 2) ≤
        (Hypergraph.cliqueExtremalNumber n 2 k : ℝ) / (n.choose 2 : ℝ) := by
      refine div_le_div_of_nonneg_left (Nat.cast_nonneg _) hchoose_pos ?_
      rw [hchoose_R]
      nlinarith
    linarith
  have hN₀_le_nm1 : (N₀ : ℝ) ≤ (n : ℝ) - 1 := by
    have : N₀ + 1 ≤ n := hn
    have hcast : (N₀ : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast this
    linarith
  have hinv_nm1 : 1 / ((n : ℝ) - 1) ≤ 1 / (N₀ : ℝ) :=
    one_div_le_one_div_of_le (Nat.cast_pos.mpr hN₀_pos) hN₀_le_nm1
  have hinv_n : 1 / (n : ℝ) ≤ 1 / (N₀ : ℝ) :=
    one_div_le_one_div_of_le (Nat.cast_pos.mpr hN₀_pos) (by linarith)
  have h2n : 2 / (n : ℝ) = 2 * (1 / (n : ℝ)) := by ring
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

end Erdos712
