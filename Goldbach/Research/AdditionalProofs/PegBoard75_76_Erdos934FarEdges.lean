/-
Copyright 2026 Formal Conjectures / PegBoard Sprint #11 Contributors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in accordance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# PegBoard Sprint #11 (Points #76-#77): Erdos Problem 934 (`h_one`, `h_two`)
Proves `Erdos934.erdos_934.variants.h_one` (`∀ d ≠ 2, h 1 d = d + 1`) and `h_two`
(Chung-Gyarfas-Tuza-Trotter 1990: `4 * h 2 d ≤ 5 * d ^ 2 + 4`, equality for even `d`).
-/
set_option autoImplicit false
namespace Erdos934

/-- The graph `G` has two edges at distance at least `t`. -/
def HasFarEdges {V : Type*} (G : SimpleGraph V) (t : ℕ) : Prop :=
  ∃ u v w x : V, G.Adj u v ∧ G.Adj w x ∧
    ∀ a ∈ ({u, v} : Set V), ∀ b ∈ ({w, x} : Set V), (t : ℕ∞) ≤ G.edist a b

/-- `h t d` is the least `m` such that every finite graph with at least `m` edges and maximum
degree at most `d` contains two edges at distance at least `t`. -/
noncomputable def h (t d : ℕ) : ℕ :=
  sInf {m : ℕ | ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
    (∀ v, (G.neighborSet v).ncard ≤ d) → m ≤ G.edgeSet.ncard → HasFarEdges G t}

private lemma one_le_edist_iff {V : Type*} {G : SimpleGraph V} {a b : V} :
    (1 : ℕ∞) ≤ G.edist a b ↔ a ≠ b := by
  cases hd : G.edist a b with
  | top => exact ⟨fun _ h => ENat.zero_ne_top (by rwa [h, SimpleGraph.edist_self] at hd), fun _ => le_top⟩
  | coe k =>
    refine ⟨fun hk h => by
      rw [h, SimpleGraph.edist_self] at hd; have hk1 : 1 ≤ k := by exact_mod_cast hk
      linarith [Nat.cast_injective hd.symm], fun hne => by
      exact_mod_cast Nat.pos_of_ne_zero fun h0 => hne (SimpleGraph.edist_eq_zero_iff.mp (by rw [hd, h0]; rfl))⟩

private lemma two_le_edist_iff {V : Type*} {G : SimpleGraph V} {a b : V} :
    (2 : ℕ∞) ≤ G.edist a b ↔ a ≠ b ∧ ¬ G.Adj a b := by
  cases hd : G.edist a b with
  | top =>
    exact ⟨fun _ => ⟨fun h => ENat.zero_ne_top (by rwa [h, SimpleGraph.edist_self] at hd),
      fun ha => ENat.natCast_ne_top 1 (by rwa [SimpleGraph.edist_eq_one_iff_adj.mpr ha] at hd)⟩, fun _ => le_top⟩
  | coe k =>
    refine ⟨fun hk => ?_, fun ⟨hne, hna⟩ => ?_⟩
    · have hk2 : 2 ≤ k := by exact_mod_cast hk
      exact ⟨fun h => by rw [h, SimpleGraph.edist_self] at hd; linarith [Nat.cast_injective hd.symm],
        fun ha => by rw [SimpleGraph.edist_eq_one_iff_adj.mpr ha] at hd; linarith [Nat.cast_injective hd.symm]⟩
    · have hk0 : k ≠ 0 := fun h0 => hne (SimpleGraph.edist_eq_zero_iff.mp (by rw [hd, h0]; rfl))
      have hk1 : k ≠ 1 := fun h1 => hna (SimpleGraph.edist_eq_one_iff_adj.mp (by rw [hd, h1]; rfl))
      exact_mod_cast (match k with | 0 => absurd rfl hk0 | 1 => absurd rfl hk1 | m + 2 => Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le m)) : 2 ≤ k)
private lemma hasFarEdges_one_iff {V : Type*} {G : SimpleGraph V} :
    HasFarEdges G 1 ↔ ∃ u v w x : V, G.Adj u v ∧ G.Adj w x ∧ u ≠ w ∧ u ≠ x ∧ v ≠ w ∧ v ≠ x :=
  ⟨fun ⟨u, v, w, x, huv, hwx, hd⟩ => ⟨u, v, w, x, huv, hwx,
    one_le_edist_iff.mp (hd u (by simp) w (by simp)), one_le_edist_iff.mp (hd u (by simp) x (by simp)),
    one_le_edist_iff.mp (hd v (by simp) w (by simp)), one_le_edist_iff.mp (hd v (by simp) x (by simp))⟩,
   fun ⟨u, v, w, x, huv, hwx, h1, h2, h3, h4⟩ => ⟨u, v, w, x, huv, hwx, fun a ha b hb => by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> exact one_le_edist_iff.mpr (by assumption)⟩⟩
private lemma hasFarEdges_two_iff {V : Type*} {G : SimpleGraph V} :
    HasFarEdges G 2 ↔ ∃ u v w x : V, G.Adj u v ∧ G.Adj w x ∧ u ≠ w ∧ u ≠ x ∧ v ≠ w ∧ v ≠ x ∧
      ¬ G.Adj u w ∧ ¬ G.Adj u x ∧ ¬ G.Adj v w ∧ ¬ G.Adj v x := by
  refine ⟨fun ⟨u, v, w, x, huv, hwx, hd⟩ => ?_, fun ⟨u, v, w, x, huv, hwx, h1, h2, h3, h4, h5, h6, h7, h8⟩ =>
    ⟨u, v, w, x, huv, hwx, fun a ha b hb => by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> exact two_le_edist_iff.mpr ⟨by assumption, by assumption⟩⟩⟩
  have h1 := two_le_edist_iff.mp (hd u (by simp) w (by simp)); have h2 := two_le_edist_iff.mp (hd u (by simp) x (by simp))
  have h3 := two_le_edist_iff.mp (hd v (by simp) w (by simp)); have h4 := two_le_edist_iff.mp (hd v (by simp) x (by simp))
  exact ⟨u, v, w, x, huv, hwx, h1.1, h2.1, h3.1, h4.1, h1.2, h2.2, h3.2, h4.2⟩
private lemma ncard_neighborSet_eq_degree {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    (G.neighborSet v).ncard = G.degree v :=
  (congrArg Set.ncard (G.coe_neighborFinset v).symm).trans ((Set.ncard_coe_finset _).trans (G.card_neighborFinset_eq_degree (v := v)))
private lemma ncard_edgeSet_eq_card {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.edgeSet.ncard = G.edgeFinset.card := (congrArg Set.ncard G.coe_edgeFinset.symm).trans (Set.ncard_coe_finset _)
private lemma mem_h_set_of_bound {t d m : ℕ}
    (hm : ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], (∀ v, G.degree v ≤ d) → ¬ HasFarEdges G t → G.edgeFinset.card < m) :
    m ∈ {k : ℕ | ∀ (n : ℕ) (G : SimpleGraph (Fin n)), (∀ v, (G.neighborSet v).ncard ≤ d) → k ≤ G.edgeSet.ncard → HasFarEdges G t} := by
  intro n G hdeg hcard
  classical
  by_contra hno
  have hlt := hm n G (fun v => by simpa [ncard_neighborSet_eq_degree] using hdeg v) hno
  rw [ncard_edgeSet_eq_card] at hcard; linarith
private lemma succ_le_h_of_witness {t d m M n : ℕ}
    (hM : ∀ (n' : ℕ) (G' : SimpleGraph (Fin n')) [DecidableRel G'.Adj], (∀ v, G'.degree v ≤ d) → ¬ HasFarEdges G' t → G'.edgeFinset.card < M)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hdeg : ∀ v, G.degree v ≤ d) (hcard : m ≤ G.edgeFinset.card) (hno : ¬ HasFarEdges G t) :
    m + 1 ≤ h t d := by
  by_contra hlt
  exact hno (Nat.sInf_mem ⟨M, mem_h_set_of_bound hM⟩ n G (fun v => by simpa [ncard_neighborSet_eq_degree] using hdeg v)
    (by rw [ncard_edgeSet_eq_card]; exact (Nat.le_of_not_lt hlt).trans hcard))
private lemma fin5_sum (f : Fin 5 → ℕ) : ∑ i : Fin 5, f i = f 0 + f 1 + f 2 + f 3 + f 4 := by
  have hu : (Finset.univ : Finset (Fin 5)) = {0, 1, 2, 3, 4} := by ext i; fin_cases i <;> simp
  have h0 : (0 : Fin 5) ∉ ({1, 2, 3, 4} : Finset (Fin 5)) := by simp
  have h1 : (1 : Fin 5) ∉ ({2, 3, 4} : Finset (Fin 5)) := by simp
  have h2 : (2 : Fin 5) ∉ ({3, 4} : Finset (Fin 5)) := by simp
  have h3 : (3 : Fin 5) ∉ ({4} : Finset (Fin 5)) := by simp
  rw [hu]; simp only [Finset.sum_insert h0, Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_insert h3, Finset.sum_singleton]; ring
private lemma fin5_cases_diff (i j : Fin 5) : j = i ∨ j = i + 1 ∨ j = i + 2 ∨ j = i + 3 ∨ j = i + 4 := by fin_cases i <;> fin_cases j <;> simp
private lemma sum_ite_one_eq_card {α : Type*} (S : Finset α) (P : α → Prop) [DecidablePred P] :
    ∑ x ∈ S, (if P x then 1 else 0) = (S.filter P).card := by
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, smul_eq_mul, mul_one]

/-! ### Part 1 (#76): `erdos_934.variants.h_one` -/

private lemma card_edges_le_of_all_incident {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u : V)
    (hinc : ∀ e ∈ G.edgeFinset, u ∈ e) : G.edgeFinset.card ≤ G.degree u := by
  have hsub : G.edgeFinset ⊆ (G.neighborFinset u).image (fun w => s(u, w)) := fun e he => by
    induction e using Sym2.ind with | _ a b =>
    have hab : G.Adj a b := SimpleGraph.mem_edgeFinset.mp he
    rcases Sym2.mem_iff.mp (hinc s(a, b) he) with rfl | rfl
    · exact Finset.mem_image.mpr ⟨b, (G.mem_neighborFinset u b).mpr hab, rfl⟩
    · exact Finset.mem_image.mpr ⟨a, (G.mem_neighborFinset u a).mpr hab.symm, Sym2.eq_swap⟩
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (le_of_eq (G.card_neighborFinset_eq_degree (v := u))))

private lemma no_far_one_card_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} (hd : d ≠ 2)
    (hdeg : ∀ v, G.degree v ≤ d) (hno : ¬ HasFarEdges G 1) : G.edgeFinset.card ≤ d := by
  have htouch : ∀ a b c e, G.Adj a b → G.Adj c e → a = c ∨ a = e ∨ b = c ∨ b = e := fun a b c e hab hce => by
    by_contra h; push Not at h; exact hno (hasFarEdges_one_iff.mpr ⟨a, b, c, e, hab, hce, h.1, h.2.1, h.2.2.1, h.2.2.2⟩)
  by_cases hempty : G.edgeFinset.Nonempty
  · obtain ⟨e0, he0⟩ := hempty
    induction e0 using Sym2.ind with | _ u v =>
    have huv : G.Adj u v := SimpleGraph.mem_edgeFinset.mp he0
    by_cases hiu : ∀ e ∈ G.edgeFinset, u ∈ e; · exact (card_edges_le_of_all_incident G u hiu).trans (hdeg u)
    by_cases hiv : ∀ e ∈ G.edgeFinset, v ∈ e; · exact (card_edges_le_of_all_incident G v hiv).trans (hdeg v)
    push Not at hiu hiv; obtain ⟨e1, he1, hu1⟩ := hiu; obtain ⟨e2, he2, hv2⟩ := hiv
    induction e1 using Sym2.ind with | _ a b =>
    induction e2 using Sym2.ind with | _ c e =>
    have hab := SimpleGraph.mem_edgeFinset.mp he1; have hce := SimpleGraph.mem_edgeFinset.mp he2
    have hau : a ≠ u := fun h => hu1 (by simp [h]); have hbu : b ≠ u := fun h => hu1 (by simp [h])
    have hcv : c ≠ v := fun h => hv2 (by simp [h]); have hev : e ≠ v := fun h => hv2 (by simp [h])
    obtain ⟨w, hvw, hwu⟩ : ∃ w, G.Adj v w ∧ w ≠ u :=
      (htouch u v a b huv hab).elim (fun h => absurd h.symm hau) fun h =>
        h.elim (fun h => absurd h.symm hbu) fun h => h.elim (fun h => ⟨b, h ▸ hab, hbu⟩) fun h => ⟨a, h ▸ hab.symm, hau⟩
    obtain ⟨z, huz, hzv⟩ : ∃ z, G.Adj u z ∧ z ≠ v :=
      (htouch u v c e huv hce).elim (fun h => ⟨e, h ▸ hce, hev⟩) fun h =>
        h.elim (fun h => ⟨c, h ▸ hce.symm, hcv⟩) fun h => h.elim (fun h => absurd h.symm hcv) fun h => absurd h.symm hev
    have hwz : w = z :=
      (htouch v w u z hvw huz).elim (fun h => absurd h.symm huv.ne) fun h =>
        h.elim (fun h => absurd h.symm hzv) fun h => h.elim (fun h => absurd h hwu) id
    subst hwz
    have htri_mem : ∀ p q, G.Adj p q → (p = u ∨ p = v) →
        s(p, q) ∈ ({s(u, v), s(u, w), s(v, w)} : Finset (Sym2 V)) := fun p q hpq hp => by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases hp with rfl | rfl
      · exact (htouch p q v w hpq hvw).elim (fun h => absurd h huv.ne) fun h =>
          h.elim (fun h => absurd h huz.ne) fun h => h.elim (fun h => Or.inl (by rw [h])) fun h => Or.inr (Or.inl (by rw [h]))
      · exact (htouch p q u w hpq huz).elim (fun h => absurd h huv.ne.symm) fun h =>
          h.elim (fun h => absurd h hvw.ne) fun h => h.elim (fun h => Or.inl (by rw [h, Sym2.eq_swap])) fun h => Or.inr (Or.inr (by rw [h]))
    have hsub : G.edgeFinset ⊆ ({s(u, v), s(u, w), s(v, w)} : Finset (Sym2 V)) := fun f hf => by
      induction f using Sym2.ind with | _ p q =>
      have hpq := SimpleGraph.mem_edgeFinset.mp hf
      exact (htouch p q u v hpq huv).elim (fun hp => htri_mem p q hpq (Or.inl hp)) fun h =>
        h.elim (fun hp => htri_mem p q hpq (Or.inr hp)) fun h =>
          h.elim (fun hq => by simpa [Sym2.eq_swap] using htri_mem q p hpq.symm (Or.inl hq))
            (fun hq => by simpa [Sym2.eq_swap] using htri_mem q p hpq.symm (Or.inr hq))
    have hc3 : G.edgeFinset.card ≤ 3 := (Finset.card_le_card hsub).trans (by
      have h1 := Finset.card_insert_le s(u, v) {s(u, w), s(v, w)}; have h2 := Finset.card_insert_le s(u, w) {s(v, w)}
      simp only [Finset.card_singleton] at h2; linarith)
    have hdu2 : 2 ≤ G.degree u := by
      rw [← G.card_neighborFinset_eq_degree (v := u)]
      have hp : ({v, w} : Finset V) ⊆ G.neighborFinset u := fun t ht =>
        (Finset.mem_insert.mp ht).elim (fun h => by rw [h]; exact (G.mem_neighborFinset u v).mpr huv)
          (fun h => by rw [Finset.mem_singleton.mp h]; exact (G.mem_neighborFinset u w).mpr huz)
      simpa [Finset.card_pair hzv.symm] using Finset.card_le_card hp
    exact hc3.trans ((Nat.eq_or_lt_of_le (hdu2.trans (hdeg u))).elim (fun h => absurd h.symm hd) id)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hempty, Finset.card_empty]; exact Nat.zero_le d

private def starGraph (d : ℕ) : SimpleGraph (Fin (d + 1)) where
  Adj i j := (i = 0 ∧ j ≠ 0) ∨ (j = 0 ∧ i ≠ 0)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact h2 h1⟩
private instance starGraphDecidableRel (d : ℕ) : DecidableRel (starGraph d).Adj := fun i j => by unfold starGraph; infer_instance
private lemma starGraph_props (d : ℕ) :
    (∀ v, (starGraph d).degree v ≤ d) ∧ (starGraph d).edgeFinset.card = d ∧ ¬ HasFarEdges (starGraph d) 1 := by
  have hdeg0 : (starGraph d).degree 0 = d := by
    rw [← (starGraph d).card_neighborFinset_eq_degree (v := 0)]
    have hnb : (starGraph d).neighborFinset 0 = Finset.univ.erase 0 := by ext j; rw [SimpleGraph.mem_neighborFinset]; simp [starGraph]
    rw [hnb, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]; exact Nat.add_sub_cancel d 1
  have hdeg_pos : ∀ v : Fin (d + 1), v ≠ 0 → (starGraph d).degree v = 1 := fun v hv => by
    rw [← (starGraph d).card_neighborFinset_eq_degree (v := v)]
    have hnb : (starGraph d).neighborFinset v = {0} := by
      ext j; rw [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
      exact ⟨fun h => h.elim (fun h1 => absurd h1.1 hv) (fun h2 => h2.1), fun h => Or.inr ⟨h, hv⟩⟩
    rw [hnb, Finset.card_singleton]
  refine ⟨fun v => ?_, ?_, ?_⟩
  · by_cases hv : v = 0; · rw [hv, hdeg0]
    · rw [hdeg_pos v hv]; exact Nat.pos_of_ne_zero fun h0 => by subst h0; exact hv (Fin.eq_zero v)
  · have hsum := (starGraph d).sum_degrees_eq_twice_card_edges
    have htot : ∑ v : Fin (d + 1), (starGraph d).degree v = 2 * d := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (d + 1))), hdeg0,
        Finset.sum_congr rfl fun v hv => hdeg_pos v (Finset.mem_erase.mp hv).1]
      simp [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]; ring
    linarith
  · rw [hasFarEdges_one_iff]; rintro ⟨u, v, w, x, huv, hwx, h1, h2, h3, h4⟩
    rcases huv with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rcases hwx with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> first | exact h1 rfl | exact h2 rfl | exact h3 rfl | exact h4 rfl

/-- Erdos Problem 934 (`h_one`): for all `d ≠ 2`, `h 1 d = d + 1`. -/
theorem erdos_934.variants.h_one : ∀ d : ℕ, d ≠ 2 → h 1 d = d + 1 := fun d hd => by
  have hup : ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d) → ¬ HasFarEdges G 1 → G.edgeFinset.card < d + 1 :=
    fun _ G _ hdeg hno => Nat.lt_succ_of_le (no_far_one_card_le G hd hdeg hno)
  obtain ⟨hdeg, hcard, hno⟩ := starGraph_props d
  exact le_antisymm (Nat.sInf_le (mem_h_set_of_bound hup)) (succ_le_h_of_witness hup (starGraph d) hdeg (le_of_eq hcard.symm) hno)

/-! ### Part 2 (#77 Lower Bound): Balanced `C₅` Blow-up on `Fin (5 * k)` -/
private def mod5 {k : ℕ} (x : Fin (5 * k)) : Fin 5 := ⟨x.val % 5, Nat.mod_lt _ (by norm_num)⟩
private def c5Fin (k : ℕ) : SimpleGraph (Fin (5 * k)) where
  Adj x y := mod5 y = mod5 x + 1 ∨ mod5 x = mod5 y + 1
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun x h => by generalize mod5 x = i at h; fin_cases i <;> rcases h with h | h <;> cases h⟩
private instance c5FinDecidableRel (k : ℕ) : DecidableRel (c5Fin k).Adj := fun x y => by unfold c5Fin; infer_instance

private lemma c5_fin5_close (a b c d : Fin 5)
    (h1 : b = a + 1 ∨ a = b + 1) (h2 : d = c + 1 ∨ c = d + 1) :
    (c = a + 1 ∨ a = c + 1) ∨ (d = a + 1 ∨ a = d + 1) ∨
    (c = b + 1 ∨ b = c + 1) ∨ (d = b + 1 ∨ b = d + 1) := by
  have aux : ∀ x y : Fin 5,
      (y = x + 1 ∨ x = y + 1) ∨ (y + 1 = x + 1 ∨ x = y + 1 + 1) ∨
      (y = x + 1 + 1 ∨ x + 1 = y + 1) ∨ (y + 1 = x + 1 + 1 ∨ x + 1 = y + 1 + 1) :=
    fun x y => by fin_cases x <;> fin_cases y <;> simp
  rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
  · exact aux a c
  · exact (aux a d).elim (Or.inr ∘ Or.inl) fun h => h.elim Or.inl fun h => h.elim (Or.inr ∘ Or.inr ∘ Or.inr) (Or.inr ∘ Or.inr ∘ Or.inl)
  · exact (aux b c).elim (Or.inr ∘ Or.inr ∘ Or.inl) fun h => h.elim (Or.inr ∘ Or.inr ∘ Or.inr) fun h => h.elim Or.inl (Or.inr ∘ Or.inl)
  · exact (aux b d).elim (Or.inr ∘ Or.inr ∘ Or.inr) fun h => h.elim (Or.inr ∘ Or.inr ∘ Or.inl) fun h => h.elim (Or.inr ∘ Or.inl) Or.inl

private lemma c5Fin_props (k : ℕ) :
    (∀ v, (c5Fin k).degree v = 2 * k) ∧ (c5Fin k).edgeFinset.card = 5 * k ^ 2 ∧
      ¬ HasFarEdges (c5Fin k) 2 := by
  have hpart : ∀ j : Fin 5, (Finset.univ.filter fun y : Fin (5 * k) => mod5 y = j).card = k := fun j => by
    suffices h : (Finset.univ.filter fun y : Fin (5 * k) => mod5 y = j).card = (Finset.univ : Finset (Fin k)).card by simpa using h
    refine Finset.card_bij (fun y _ => ⟨y.val / 5, Nat.div_lt_of_lt_mul (by linarith [y.isLt])⟩) (fun _ _ => Finset.mem_univ _)
      (fun y1 hy1 y2 hy2 heq => Fin.ext (by
        have h1 : y1.val % 5 = j.val := congrArg Fin.val (Finset.mem_filter.mp hy1).2
        have h2 : y2.val % 5 = j.val := congrArg Fin.val (Finset.mem_filter.mp hy2).2
        have hd : y1.val / 5 = y2.val / 5 := congrArg Fin.val heq
        linarith [Nat.div_add_mod y1.val 5, Nat.div_add_mod y2.val 5]))
      (fun r _ => ⟨⟨5 * r.val + j.val, by have h1 : r.val + 1 ≤ k := r.isLt; have h2 : j.val < 5 := j.isLt; nlinarith⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.ext (by change (5 * r.val + j.val) % 5 = j.val; rw [Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt])⟩,
        Fin.ext (by change (5 * r.val + j.val) / 5 = r.val; rw [Nat.mul_add_div (by norm_num), Nat.div_eq_of_lt j.isLt, add_zero])⟩)
  have hdeg : ∀ v, (c5Fin k).degree v = 2 * k := fun v => by
    rw [← (c5Fin k).card_neighborFinset_eq_degree (v := v)]
    set a := mod5 v + 1; set b := mod5 v - 1
    have hab : a ≠ b := by dsimp only [a, b]; generalize mod5 v = i; fin_cases i <;> intro h <;> cases h
    have hnb : (c5Fin k).neighborFinset v =
        (Finset.univ.filter fun y => mod5 y = a) ∪ (Finset.univ.filter fun y => mod5 y = b) := by
      ext y; rw [SimpleGraph.mem_neighborFinset]; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, a, b]
      exact ⟨fun h => h.elim Or.inl fun h2 => Or.inr (eq_sub_of_add_eq h2.symm), fun h => h.elim Or.inl fun h2 => Or.inr (eq_add_of_sub_eq h2.symm)⟩
    have hd : Disjoint (Finset.univ.filter fun y : Fin (5 * k) => mod5 y = a) (Finset.univ.filter fun y : Fin (5 * k) => mod5 y = b) :=
      Finset.disjoint_left.mpr fun y h1 h2 => hab ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    rw [hnb, Finset.card_union_of_disjoint hd, hpart a, hpart b]; ring
  refine ⟨hdeg, ?_, ?_⟩
  · have hsum := (c5Fin k).sum_degrees_eq_twice_card_edges
    have htot : ∑ v : Fin (5 * k), (c5Fin k).degree v = 2 * (5 * k ^ 2) := by
      simp only [hdeg, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; ring
    linarith
  · rw [hasFarEdges_two_iff]; rintro ⟨u, v, w, x, huv, hwx, _, _, _, _, hauw, haux, havw, havx⟩
    rcases c5_fin5_close (mod5 u) (mod5 v) (mod5 w) (mod5 x) huv hwx with h | h | h | h <;>
      first | exact hauw h | exact haux h | exact havw h | exact havx h

/-! ### Part 3 (#77 Upper Bound): Unified Theorem (`4 * |E(H)| ≤ s ^ 2`) -/
private def Is2K2Free {V : Type*} (H : SimpleGraph V) : Prop :=
  ∀ u v w x : V, H.Adj u v → H.Adj w x → u = w ∨ u = x ∨ v = w ∨ v = x ∨ H.Adj u w ∨ H.Adj u x ∨ H.Adj v w ∨ H.Adj v x
private lemma Is2K2Free.adj_of_disj {V : Type*} {H : SimpleGraph V} (h : Is2K2Free H)
    {u v w x : V} (huv : H.Adj u v) (hwx : H.Adj w x) (h1 : u ≠ w) (h2 : u ≠ x) (h3 : v ≠ w) (h4 : v ≠ x) :
    H.Adj u w ∨ H.Adj u x ∨ H.Adj v w ∨ H.Adj v x :=
  (h u v w x huv hwx).elim (fun r => absurd r h1) fun r => r.elim (fun r => absurd r h2) fun r =>
    r.elim (fun r => absurd r h3) fun r => r.elim (fun r => absurd r h4) id
private lemma Is2K2Free.adj_snd {V : Type*} {H : SimpleGraph V} (h : Is2K2Free H)
    {u v w x : V} (huv : H.Adj u v) (hwx : H.Adj w x)
    (h1 : u ≠ w) (h2 : u ≠ x) (h3 : v ≠ w) (h4 : v ≠ x) (h5 : ¬ H.Adj u w) (h6 : ¬ H.Adj u x) : H.Adj v w ∨ H.Adj v x :=
  (h.adj_of_disj huv hwx h1 h2 h3 h4).elim (fun r => absurd r h5) fun r => r.elim (fun r' => absurd r' h6) id
private def degIn {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj] (S : Finset V) (u : V) : ℕ :=
  (H.neighborFinset u ∩ S).card
private lemma degIn_eq_sum {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj] (S : Finset V) (u : V) : degIn H S u = ∑ v ∈ S, if H.Adj u v then 1 else 0 := by
  rw [sum_ite_one_eq_card]; unfold degIn; congr 1; ext v; simp [SimpleGraph.mem_neighborFinset, and_comm]
private lemma degIn_add_sdiff {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj] (T : Finset V) (u : V) : degIn H T u + degIn H (Finset.univ \ T) u = H.degree u := by
  unfold degIn
  have hd : Disjoint (H.neighborFinset u ∩ T) (H.neighborFinset u ∩ (Finset.univ \ T)) :=
    Finset.disjoint_left.mpr fun v h1 h2 => (Finset.mem_sdiff.mp (Finset.mem_inter.mp h2).2).2 (Finset.mem_inter.mp h1).2
  rw [← Finset.card_union_of_disjoint hd, ← H.card_neighborFinset_eq_degree (v := u)]
  congr 1; ext v; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_univ, true_and]
  by_cases hv : v ∈ T <;> simp [hv]
private lemma sum_degIn_comm {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj] (A B : Finset V) : ∑ u ∈ A, degIn H B u = ∑ v ∈ B, degIn H A v := by
  simp_rw [degIn_eq_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => ?_
  by_cases h : H.Adj u v; simp [h, h.symm]; have h' : ¬ H.Adj v u := fun hvu => h hvu.symm; simp [h, h']
private lemma degIn_triangle_self {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj] {a b c : V} (hab : H.Adj a b) (hac : H.Adj a c) (hbc : H.Adj b c) :
    degIn H {a, b, c} a = 2 ∧ degIn H {a, b, c} b = 2 ∧ degIn H {a, b, c} c = 2 := by
  have aux : ∀ x y z : V, H.Adj x y → H.Adj x z → H.Adj y z → degIn H {x, y, z} x = 2 := fun x y z hxy hxz hyz => by
    unfold degIn
    have heq : H.neighborFinset x ∩ {x, y, z} = {y, z} := by
      ext t; simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun ⟨hxt, ht⟩ => by rcases ht with rfl | rfl | rfl; exact absurd hxt (H.loopless.irrefl _); exact Or.inl rfl; exact Or.inr rfl,
        fun ht => ht.elim (fun h => ⟨h ▸ hxy, Or.inr (Or.inl h)⟩) (fun h => ⟨h ▸ hxz, Or.inr (Or.inr h)⟩)⟩
    rw [heq, Finset.card_pair hyz.ne]
  exact ⟨aux a b c hab hac hbc,
    by rw [show ({a, b, c} : Finset V) = {b, a, c} by ext t; simp [or_left_comm]]; exact aux b a c hab.symm hbc hac,
    by rw [show ({a, b, c} : Finset V) = {c, a, b} by ext t; simp [or_comm, or_left_comm]]; exact aux c a b hac.symm hbc.symm hab⟩
private lemma edge_in_nb_biUnion {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (x a b : V) (hab : G.Adj a b) (h : a = x ∨ b = x ∨ G.Adj x a ∨ G.Adj x b) :
    s(a, b) ∈ (G.neighborFinset x).biUnion fun y => (G.neighborFinset y).image fun z => s(y, z) := by
  rcases h with rfl | rfl | ha | hb
  · exact Finset.mem_biUnion.mpr ⟨b, (G.mem_neighborFinset a b).mpr hab, Finset.mem_image.mpr ⟨a, (G.mem_neighborFinset b a).mpr hab.symm, Sym2.eq_swap⟩⟩
  · exact Finset.mem_biUnion.mpr ⟨a, (G.mem_neighborFinset b a).mpr hab.symm, Finset.mem_image.mpr ⟨b, (G.mem_neighborFinset a b).mpr hab, rfl⟩⟩
  · exact Finset.mem_biUnion.mpr ⟨a, (G.mem_neighborFinset x a).mpr ha, Finset.mem_image.mpr ⟨b, (G.mem_neighborFinset a b).mpr hab, rfl⟩⟩
  · exact Finset.mem_biUnion.mpr ⟨b, (G.mem_neighborFinset x b).mpr hb, Finset.mem_image.mpr ⟨a, (G.mem_neighborFinset b a).mpr hab.symm, Sym2.eq_swap⟩⟩

private lemma triangle_identities {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] (h2k2 : Is2K2Free H)
    {a b c : V} (hab : H.Adj a b) (hac : H.Adj a c) (hbc : H.Adj b c) :
    let T : Finset V := {a, b, c}; let U : Finset V := Finset.univ \ T
    (∑ v ∈ U, degIn H T v) + 6 = H.degree a + H.degree b + H.degree c ∧
    2 * H.edgeFinset.card + 6 = 2 * (H.degree a + H.degree b + H.degree c) + ∑ v ∈ U, degIn H U v ∧
    (∀ u ∈ U, ∀ v ∈ U, H.Adj u v → 2 ≤ degIn H T u + degIn H T v) ∧
    ∑ v ∈ U, degIn H U v ≤ ∑ v ∈ U, degIn H T v * degIn H U v ∧
    ∑ v ∈ U, degIn H T v * degIn H U v =
      (∑ v ∈ H.neighborFinset a ∩ U, degIn H U v) + (∑ v ∈ H.neighborFinset b ∩ U, degIn H U v) +
      (∑ v ∈ H.neighborFinset c ∩ U, degIn H U v) := by
  intro T U
  have h1 : a ∉ ({b, c} : Finset V) := by simp [hab.ne, hac.ne]
  have h2 : b ∉ ({c} : Finset V) := by simp [hbc.ne]
  have ⟨hda, hdb, hdc⟩ := degIn_triangle_self H hab hac hbc
  have hsumT : ∑ t ∈ T, H.degree t = H.degree a + H.degree b + H.degree c := by
    simp only [T, Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_singleton]; ring
  have hTT : ∑ t ∈ T, degIn H T t = 6 := by simp only [T, Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_singleton]; linarith
  have hdegT : ∑ t ∈ T, (degIn H T t + degIn H U t) = ∑ t ∈ T, H.degree t := Finset.sum_congr rfl fun t _ => degIn_add_sdiff H T t
  rw [Finset.sum_add_distrib, hTT, sum_degIn_comm H T U, hsumT] at hdegT
  have hpart : ∑ v : V, H.degree v = (∑ t ∈ T, H.degree t) + ∑ v ∈ U, H.degree v := by
    rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.subset_univ T)]
  have hdegU : ∑ v ∈ U, H.degree v = (∑ v ∈ U, degIn H T v) + ∑ v ∈ U, degIn H U v := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun v _ => (degIn_add_sdiff H T v).symm
  have hge2 : ∀ u ∈ U, ∀ v ∈ U, H.Adj u v → 2 ≤ degIn H T u + degIn H T v := fun u hu v hv huv => by
    have hhit : ∀ x ∈ T, ∀ y ∈ T, H.Adj x y → H.Adj u x ∨ H.Adj u y ∨ H.Adj v x ∨ H.Adj v y := fun x hx y hy hxy =>
      h2k2.adj_of_disj huv hxy (fun h => (Finset.mem_sdiff.mp hu).2 (h ▸ hx)) (fun h => (Finset.mem_sdiff.mp hu).2 (h ▸ hy))
        (fun h => (Finset.mem_sdiff.mp hv).2 (h ▸ hx)) (fun h => (Finset.mem_sdiff.mp hv).2 (h ▸ hy))
    have hc1 := hhit a (by simp [T]) b (by simp [T]) hab
    have hc2 := hhit a (by simp [T]) c (by simp [T]) hac
    have hc3 := hhit b (by simp [T]) c (by simp [T]) hbc
    have hexp : ∀ w, degIn H T w = (if H.Adj w a then 1 else 0) + (if H.Adj w b then 1 else 0) + (if H.Adj w c then 1 else 0) :=
      fun w => by rw [degIn_eq_sum]; simp only [T, Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_singleton]; ring
    rw [hexp u, hexp v]
    by_cases hua : H.Adj u a <;> by_cases hub : H.Adj u b <;> by_cases huc : H.Adj u c <;>
      by_cases hva : H.Adj v a <;> by_cases hvb : H.Adj v b <;> by_cases hvc : H.Adj v c <;> simp_all
  have hUle : ∑ v ∈ U, degIn H U v ≤ ∑ v ∈ U, degIn H T v * degIn H U v := by
    have hlhs : ∑ u ∈ U, degIn H T u * degIn H U u = ∑ u ∈ U, ∑ v ∈ U, if H.Adj u v then degIn H T u else 0 :=
      Finset.sum_congr rfl fun u _ => by rw [degIn_eq_sum H U u, Finset.mul_sum]; exact Finset.sum_congr rfl fun v _ => by split_ifs <;> simp
    have hsym : ∑ u ∈ U, ∑ v ∈ U, (if H.Adj u v then degIn H T u else 0) = ∑ u ∈ U, ∑ v ∈ U, if H.Adj u v then degIn H T v else 0 := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
      by_cases h : H.Adj v u; simp [h, h.symm]; have h' : ¬ H.Adj u v := fun huv => h huv.symm; simp [h, h']
    have hA : 2 * ∑ u ∈ U, degIn H U u = ∑ u ∈ U, ∑ v ∈ U, if H.Adj u v then 2 else 0 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ => by rw [degIn_eq_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun v _ => by split_ifs <;> simp
    have hB : 2 * ∑ u ∈ U, degIn H T u * degIn H U u = ∑ u ∈ U, ∑ v ∈ U, if H.Adj u v then degIn H T u + degIn H T v else 0 := by
      rw [two_mul, hlhs]; nth_rw 2 [hsym]; rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun u _ => by rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun v _ => by split_ifs <;> simp
    have h2le : 2 * ∑ u ∈ U, degIn H U u ≤ 2 * ∑ u ∈ U, degIn H T u * degIn H U u := by
      rw [hA, hB]; exact Finset.sum_le_sum fun u hu => Finset.sum_le_sum fun v hv => by split_ifs with huv; exact hge2 u hu v hv huv; exact le_rfl
    linarith
  have hnb : ∑ v ∈ U, degIn H T v * degIn H U v =
      (∑ v ∈ H.neighborFinset a ∩ U, degIn H U v) + (∑ v ∈ H.neighborFinset b ∩ U, degIn H U v) + (∑ v ∈ H.neighborFinset c ∩ U, degIn H U v) := by
    have hst : ∀ t, ∑ v ∈ H.neighborFinset t ∩ U, degIn H U v = ∑ v ∈ U, if H.Adj v t then degIn H U v else 0 := fun t => by
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]; refine Finset.sum_congr ?_ fun _ _ => rfl; ext v
      simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_filter]; exact ⟨fun ⟨h1, h2⟩ => ⟨h2, h1.symm⟩, fun ⟨h2, h1⟩ => ⟨h1.symm, h2⟩⟩
    rw [hst a, hst b, hst c, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [degIn_eq_sum]; simp only [T, Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_singleton]
    by_cases ha : H.Adj v a <;> by_cases hb : H.Adj v b <;> by_cases hc : H.Adj v c <;> simp [ha, hb, hc] <;> ring
  exact ⟨by linarith, by linarith [H.sum_degrees_eq_twice_card_edges], hge2, hUle, hnb⟩

/-! #### Case 1: Graphs Containing a Triangle -/

private lemma subcase1b_alg {e S M s db dc : ℕ}
    (hS : S = M + db + dc) (hSs : S ≤ s) (hM2 : 2 ≤ M) (hdb2 : 2 ≤ db) (hdc2 : 2 ≤ dc)
    (hcomb : 2 * e + 6 ≤ 2 * S + (M - 2) * (s - M - 1) + (db - 2) * (M - 1) + (dc - 2) * (M - 1)) :
    4 * e ≤ s ^ 2 := by
  have hcz := Int.ofNat_le.mpr hcomb; have hM1 : 1 ≤ M := by linarith
  have hsMz : ((s - M - 1 : ℕ) : ℤ) = (s : ℤ) - M - 1 := by
    rw [Nat.cast_sub (Nat.le_sub_of_add_le (by linarith)), Nat.cast_sub (by linarith)]; ring
  push_cast [Nat.cast_sub hM2, Nat.cast_sub hM1, Nat.cast_sub hdb2, Nat.cast_sub hdc2, hsMz] at hcz
  have hSz : (S : ℤ) = (M : ℤ) + db + dc := by exact_mod_cast hS
  have hstep : (S : ℤ) * ((M : ℤ) + 1) ≤ (s : ℤ) * ((M : ℤ) + 1) := mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr hSs) (by positivity)
  have hrew : 2 * (S : ℤ) + ((M : ℤ) - 2) * ((s : ℤ) - M - 1) + ((db : ℤ) - 2) * ((M : ℤ) - 1) + ((dc : ℤ) - 2) * ((M : ℤ) - 1) - 6 =
      (S : ℤ) * ((M : ℤ) + 1) + (M : ℤ) * s - 2 * (M : ℤ) ^ 2 - 2 * M - 2 * s := by rw [hSz]; ring
  have hid : (s : ℤ) ^ 2 - 2 * ((s : ℤ) * ((M : ℤ) + 1) + (M : ℤ) * s - 2 * (M : ℤ) ^ 2 - 2 * M - 2 * s) =
      (2 * (M : ℤ) - s) ^ 2 + 4 * M + 2 * s := by ring
  exact Int.ofNat_le.mp (by exact_mod_cast (by linarith [sq_nonneg (2 * (M : ℤ) - s), Nat.cast_nonneg (α := ℤ) M, Nat.cast_nonneg (α := ℤ) s] : (4 * e : ℤ) ≤ (s : ℤ) ^ 2))

private lemma subcase1c_alg {e S M s d0 d1 d2 n0 n1 n2 a1 a2 : ℕ}
    (hS : S = d0 + d1 + d2) (hSs : S ≤ s) (h2M : s < 2 * M) (hM1 : 1 ≤ M) (hsM2 : M + 2 ≤ s)
    (h0 : n0 + 2 = d0) (h1 : n1 + 2 = d1) (h2 : n2 + 2 = d2)
    (ha1 : a1 ≤ n1) (ha2 : a2 ≤ n2) (hge : M - 1 ≤ a1 + a2)
    (hc : 2 * e + 6 ≤ 2 * S + (n0 * (M - 1) + (a1 * (s - M - 1) + (n1 - a1) * (M - 1)) +
      (a2 * (s - M - 1) + (n2 - a2) * (M - 1)))) : 4 * e ≤ s ^ 2 := by
  have hcz := Int.ofNat_le.mpr hc
  have hsMz : ((s - M - 1 : ℕ) : ℤ) = (s : ℤ) - M - 1 := by
    rw [Nat.cast_sub (Nat.le_sub_of_add_le (by linarith)), Nat.cast_sub (by linarith)]; ring
  push_cast [Nat.cast_sub hM1, Nat.cast_sub ha1, Nat.cast_sub ha2, hsMz] at hcz
  have hgez : (M : ℤ) - 1 ≤ (a1 : ℤ) + a2 := by
    have := Int.ofNat_le.mpr hge; rw [Nat.cast_sub hM1] at this; push_cast at this ⊢; exact this
  have hn0' : (n0 : ℤ) + 6 + n1 + n2 = S := by exact_mod_cast (by linarith : n0 + 6 + n1 + n2 = S)
  have hrew : 2 * (S : ℤ) + ((n0 : ℤ) * ((M : ℤ) - 1) + ((a1 : ℤ) * ((s : ℤ) - M - 1) + ((n1 : ℤ) - a1) * ((M : ℤ) - 1)) +
      ((a2 : ℤ) * ((s : ℤ) - M - 1) + ((n2 : ℤ) - a2) * ((M : ℤ) - 1))) - 6 =
      (S : ℤ) * ((M : ℤ) + 1) - 6 * (M : ℤ) - ((a1 : ℤ) + a2) * (2 * (M : ℤ) - s) := by
    rw [show (n0 : ℤ) = S - 6 - n1 - n2 by linarith]; ring
  have hs1 : ((M : ℤ) - 1) * (2 * (M : ℤ) - s) ≤ ((a1 : ℤ) + a2) * (2 * (M : ℤ) - s) :=
    mul_le_mul_of_nonneg_right hgez (sub_nonneg.mpr (le_of_lt (by exact_mod_cast h2M)))
  have hs2 : (S : ℤ) * ((M : ℤ) + 1) ≤ (s : ℤ) * ((M : ℤ) + 1) := mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr hSs) (by positivity)
  have hid : (s : ℤ) ^ 2 - 2 * ((s : ℤ) * ((M : ℤ) + 1) - 6 * (M : ℤ) - ((M : ℤ) - 1) * (2 * (M : ℤ) - s)) = (2 * (M : ℤ) - s) ^ 2 + 8 * M := by ring
  exact Int.ofNat_le.mp (by exact_mod_cast (by linarith [sq_nonneg (2 * (M : ℤ) - s), Nat.cast_nonneg (α := ℤ) M] : (4 * e : ℤ) ≤ (s : ℤ) ^ 2))

private lemma star_case_triangle {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {s : ℕ}
    (h2k2 : Is2K2Free H) (hedge : ∀ u v, H.Adj u v → H.degree u + H.degree v ≤ s)
    (htri_sum : ∀ a b c, H.Adj a b → H.Adj a c → H.Adj b c → H.degree a + H.degree b + H.degree c ≤ s)
    (htri : ∃ a b c : V, H.Adj a b ∧ H.Adj a c ∧ H.Adj b c) : 4 * H.edgeFinset.card ≤ s ^ 2 := by
  obtain ⟨a0, b0, c0, hab0, hac0, hbc0⟩ := htri
  obtain ⟨u0, _, hu0_max⟩ := Finset.exists_max_image (Finset.univ : Finset V) (fun v => H.degree v) ⟨a0, Finset.mem_univ _⟩
  set M := H.degree u0; have hdegM : ∀ v, H.degree v ≤ M := fun v => hu0_max v (Finset.mem_univ v)
  have hdegU_le : ∀ (T : Finset V) (t : V) (_ : t ∈ T) (v : V),
      v ∈ H.neighborFinset t ∩ (Finset.univ \ T) → degIn H (Finset.univ \ T) v ≤ H.degree v - 1 := fun T t ht v hv => by
    have hdt1 : 1 ≤ degIn H T v := Finset.card_pos.mpr ⟨t, Finset.mem_inter.mpr
      ⟨(H.mem_neighborFinset v t).mpr ((H.mem_neighborFinset t v).mp (Finset.mem_inter.mp hv).1).symm, ht⟩⟩
    exact Nat.le_sub_of_add_le (by linarith [degIn_add_sdiff H T v])
  have hnb_card : ∀ (T : Finset V) (t : V), degIn H T t = 2 → (H.neighborFinset t ∩ (Finset.univ \ T)).card + 2 = H.degree t :=
    fun T t ht => by have := degIn_add_sdiff H T t; unfold degIn at this ht; linarith
  have hsum_M : ∀ (T : Finset V) (t : V) (_ : t ∈ T),
      ∑ v ∈ H.neighborFinset t ∩ (Finset.univ \ T), degIn H (Finset.univ \ T) v ≤ (H.neighborFinset t ∩ (Finset.univ \ T)).card * (M - 1) :=
    fun T t ht => (Finset.sum_le_sum fun v hv => (hdegU_le T t ht v hv).trans (Nat.sub_le_sub_right (hdegM v) 1)).trans (by rw [Finset.sum_const, smul_eq_mul])
  by_cases h2M : 2 * M ≤ s
  · let T : Finset V := {a0, b0, c0}; let U : Finset V := Finset.univ \ T
    set S := H.degree a0 + H.degree b0 + H.degree c0; have hSs : S ≤ s := htri_sum a0 b0 c0 hab0 hac0 hbc0
    obtain ⟨hsumU, h2E, _, hUle, _⟩ := triangle_identities h2k2 hab0 hac0 hbc0
    change ∑ v ∈ U, degIn H T v + 6 = S at hsumU; change 2 * H.edgeFinset.card + 6 = 2 * S + ∑ v ∈ U, degIn H U v at h2E
    change ∑ v ∈ U, degIn H U v ≤ ∑ v ∈ U, degIn H T v * degIn H U v at hUle
    have hS6 : 6 ≤ S := (Nat.le_add_left 6 _).trans hsumU.le; have hs2 : 2 ≤ s := by linarith
    have h2w : 2 * ∑ v ∈ U, degIn H T v * degIn H U v ≤ (S - 6) * (s - 2) := by
      rw [Finset.mul_sum]
      calc ∑ v ∈ U, 2 * (degIn H T v * degIn H U v) ≤ ∑ v ∈ U, degIn H T v * (s - 2) := Finset.sum_le_sum fun v _ => by
            have h2v : 2 * H.degree v ≤ s := le_trans (Nat.mul_le_mul_left 2 (hdegM v)) h2M
            by_cases ht0 : degIn H T v = 0; · simp [ht0]
            have ht1 : 1 ≤ degIn H T v := Nat.pos_of_ne_zero ht0
            calc 2 * (degIn H T v * degIn H U v) = degIn H T v * (2 * degIn H U v) := by ring
              _ ≤ degIn H T v * (s - 2) := Nat.mul_le_mul_left _ (Nat.le_sub_of_add_le (by linarith [degIn_add_sdiff H T v]))
        _ = (S - 6) * (s - 2) := by rw [← Finset.sum_mul, Nat.eq_sub_of_add_eq hsumU]
    have h' := Int.ofNat_le.mpr (by linarith : 4 * H.edgeFinset.card + 12 ≤ 4 * S + (S - 6) * (s - 2))
    push_cast [Nat.cast_sub hS6, Nat.cast_sub hs2] at h'
    have hSsz : (S : ℤ) ≤ s := Int.ofNat_le.mpr hSs
    exact Int.ofNat_le.mp (by exact_mod_cast (by nlinarith [Nat.cast_nonneg (α := ℤ) s] : (4 * H.edgeFinset.card : ℤ) ≤ (s : ℤ) ^ 2))
  · push Not at h2M
    by_cases hu0tri : ∃ b c : V, H.Adj u0 b ∧ H.Adj u0 c ∧ H.Adj b c
    · obtain ⟨b, c, hub, huc, hbc⟩ := hu0tri
      let T : Finset V := {u0, b, c}; let U : Finset V := Finset.univ \ T
      set S := M + H.degree b + H.degree c; have hSs : S ≤ s := htri_sum u0 b c hub huc hbc
      obtain ⟨_, h2E, _, hUle, hnb⟩ := triangle_identities h2k2 hub huc hbc
      have hM_def : M = H.degree u0 := rfl; have hS_def : S = M + H.degree b + H.degree c := rfl
      change 2 * H.edgeFinset.card + 6 = 2 * S + ∑ v ∈ U, degIn H U v at h2E
      change ∑ v ∈ U, degIn H U v ≤ ∑ v ∈ U, degIn H T v * degIn H U v at hUle
      change ∑ v ∈ U, degIn H T v * degIn H U v = ∑ v ∈ H.neighborFinset u0 ∩ U, degIn H U v +
        ∑ v ∈ H.neighborFinset b ∩ U, degIn H U v + ∑ v ∈ H.neighborFinset c ∩ U, degIn H U v at hnb
      have ⟨hduT, hdbT, hdcT⟩ := degIn_triangle_self H hub huc hbc
      have hcu := hnb_card T u0 hduT; have hcb := hnb_card T b hdbT; have hcc := hnb_card T c hdcT
      have hsu : ∑ v ∈ H.neighborFinset u0 ∩ U, degIn H U v ≤ (M - 2) * (s - M - 1) :=
        (Finset.sum_le_sum fun v hv => (hdegU_le T u0 (by simp [T]) v hv).trans
          (Nat.sub_le_sub_right (Nat.le_sub_of_add_le (show H.degree v + M ≤ s by
            linarith [hedge u0 v ((H.mem_neighborFinset u0 v).mp (Finset.mem_inter.mp hv).1)])) 1)).trans
          (by rw [Finset.sum_const, smul_eq_mul, Nat.eq_sub_of_add_eq hcu])
      have hsb := (hsum_M T b (by simp [T])).trans (by rw [Nat.eq_sub_of_add_eq hcb])
      have hsc := (hsum_M T c (by simp [T])).trans (by rw [Nat.eq_sub_of_add_eq hcc])
      exact subcase1b_alg hS_def hSs (by linarith) (by linarith) (by linarith) (by linarith)
    · push Not at hu0tri
      let T : Finset V := {a0, b0, c0}; let U : Finset V := Finset.univ \ T
      set S := H.degree a0 + H.degree b0 + H.degree c0; have hSs : S ≤ s := htri_sum a0 b0 c0 hab0 hac0 hbc0
      obtain ⟨hsumU0, _, hge20, _, _⟩ := triangle_identities h2k2 hab0 hac0 hbc0
      change ∑ v ∈ U, degIn H T v + 6 = S at hsumU0
      have hu0_notT : u0 ∉ T := by
        simp only [T, Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun h => hu0tri b0 c0 (h ▸ hab0) (h ▸ hac0) hbc0, fun h => hu0tri a0 c0 (h ▸ hab0.symm) (h ▸ hbc0) hac0,
          fun h => hu0tri a0 b0 (h ▸ hac0.symm) (h ▸ hbc0.symm) hab0⟩
      have hu0_hit : H.Adj u0 a0 ∨ H.Adj u0 b0 ∨ H.Adj u0 c0 := by
        by_contra hnone; push Not at hnone
        have hsub : H.neighborFinset u0 ⊆ U := fun v hv => by
          have huv := (H.mem_neighborFinset u0 v).mp hv
          simp only [U, T, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_and, not_or]
          exact ⟨fun h => hnone.1 (h ▸ huv), fun h => hnone.2.1 (h ▸ huv), fun h => hnone.2.2 (h ▸ huv)⟩
        have h2Mle : 2 * M ≤ ∑ v ∈ U, degIn H T v :=
          calc 2 * M = ∑ _v ∈ H.neighborFinset u0, 2 := by simp [M, H.card_neighborFinset_eq_degree (v := u0), mul_comm]
            _ ≤ ∑ v ∈ H.neighborFinset u0, degIn H T v := Finset.sum_le_sum fun v hv => by
                have h2 := hge20 u0 (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hu0_notT⟩) v (hsub hv) ((H.mem_neighborFinset u0 v).mp hv)
                have h0 : degIn H T u0 = 0 := by rw [degIn_eq_sum]; simp [T, hnone.1, hnone.2.1, hnone.2.2]
                linarith
            _ ≤ ∑ v ∈ U, degIn H T v := Finset.sum_le_sum_of_subset hsub
        linarith
      obtain ⟨t0, t1, t2, ht01, ht02, ht12, hu0t0, hu0t1, hu0t2⟩ :
          ∃ t0 t1 t2 : V, H.Adj t0 t1 ∧ H.Adj t0 t2 ∧ H.Adj t1 t2 ∧ H.Adj u0 t0 ∧ ¬ H.Adj u0 t1 ∧ ¬ H.Adj u0 t2 :=
        hu0_hit.elim (fun ha => ⟨a0, b0, c0, hab0, hac0, hbc0, ha, fun h => hu0tri a0 b0 ha h hab0, fun h => hu0tri a0 c0 ha h hac0⟩)
          fun h => h.elim (fun hb => ⟨b0, a0, c0, hab0.symm, hbc0, hac0, hb, fun h => hu0tri a0 b0 h hb hab0, fun h => hu0tri b0 c0 hb h hbc0⟩)
            (fun hc => ⟨c0, a0, b0, hac0.symm, hbc0.symm, hab0, hc, fun h => hu0tri a0 c0 h hc hac0, fun h => hu0tri b0 c0 h hc hbc0⟩)
      let T' : Finset V := {t0, t1, t2}; let U' : Finset V := Finset.univ \ T'
      set S' := H.degree t0 + H.degree t1 + H.degree t2; have hS's : S' ≤ s := htri_sum t0 t1 t2 ht01 ht02 ht12
      obtain ⟨_, h2E', _, hUle', hnb'⟩ := triangle_identities h2k2 ht01 ht02 ht12
      change 2 * H.edgeFinset.card + 6 = 2 * S' + ∑ v ∈ U', degIn H U' v at h2E'
      change ∑ v ∈ U', degIn H U' v ≤ ∑ v ∈ U', degIn H T' v * degIn H U' v at hUle'
      change ∑ v ∈ U', degIn H T' v * degIn H U' v = ∑ v ∈ H.neighborFinset t0 ∩ U', degIn H U' v +
        ∑ v ∈ H.neighborFinset t1 ∩ U', degIn H U' v + ∑ v ∈ H.neighborFinset t2 ∩ U', degIn H U' v at hnb'
      have hM_def : M = H.degree u0 := rfl; have hM1 : 1 ≤ M := Finset.card_pos.mpr ⟨t0, (H.mem_neighborFinset u0 t0).mpr hu0t0⟩
      have ⟨hdt0T, hdt1T, hdt2T⟩ := degIn_triangle_self H ht01 ht02 ht12
      have hc0 := hnb_card T' t0 hdt0T; have hc1 := hnb_card T' t1 hdt1T; have hc2 := hnb_card T' t2 hdt2T
      have hsM2 : M + 2 ≤ s := by linarith [hedge u0 t0 hu0t0]
      set A1 := (H.neighborFinset t1 ∩ U') ∩ H.neighborFinset u0; set A2 := (H.neighborFinset t2 ∩ U') ∩ H.neighborFinset u0
      have hcov : (H.neighborFinset u0).erase t0 ⊆ A1 ∪ A2 := fun v hv => by
        rw [Finset.mem_erase, H.mem_neighborFinset] at hv; obtain ⟨hvt0, hu0v⟩ := hv
        have hvU' : v ∈ U' := by simp [U', T', hvt0]; exact ⟨fun h => hu0t1 (h ▸ hu0v), fun h => hu0t2 (h ▸ hu0v)⟩
        exact (h2k2.adj_snd hu0v ht12 (fun h => hu0tri t0 t2 (h ▸ ht01.symm) (h ▸ ht12) ht02)
          (fun h => hu0tri t0 t1 (h ▸ ht02.symm) (h ▸ ht12.symm) ht01) (fun h => hu0t1 (h ▸ hu0v)) (fun h => hu0t2 (h ▸ hu0v)) hu0t1 hu0t2).elim
          (fun h => Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨(H.mem_neighborFinset t1 v).mpr h.symm, hvU'⟩, (H.mem_neighborFinset u0 v).mpr hu0v⟩))
          (fun h => Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨(H.mem_neighborFinset t2 v).mpr h.symm, hvU'⟩, (H.mem_neighborFinset u0 v).mpr hu0v⟩))
      have hc_ge : M - 1 ≤ A1.card + A2.card := by
        have h1 := Finset.card_le_card hcov
        rw [Finset.card_erase_of_mem ((H.mem_neighborFinset u0 t0).mpr hu0t0), H.card_neighborFinset_eq_degree (v := u0)] at h1
        exact h1.trans (Finset.card_union_le A1 A2)
      have hsplit : ∀ (t : V) (_ : t ∈ T'),
          ∑ v ∈ H.neighborFinset t ∩ U', degIn H U' v ≤ ((H.neighborFinset t ∩ U') ∩ H.neighborFinset u0).card * (s - M - 1) +
            ((H.neighborFinset t ∩ U').card - ((H.neighborFinset t ∩ U') ∩ H.neighborFinset u0).card) * (M - 1) := by
        intro t ht; set N := H.neighborFinset t ∩ U'; set A := N ∩ H.neighborFinset u0
        rw [← Finset.sum_sdiff (Finset.inter_subset_left : A ⊆ N), add_comm]
        exact Nat.add_le_add
          ((Finset.sum_le_sum fun v hv => (hdegU_le T' t ht v (Finset.mem_inter.mp hv).1).trans
            (Nat.sub_le_sub_right (Nat.le_sub_of_add_le (show H.degree v + M ≤ s by
              linarith [hedge u0 v ((H.mem_neighborFinset u0 v).mp (Finset.mem_inter.mp hv).2)])) 1)).trans (by rw [Finset.sum_const, smul_eq_mul]))
          ((Finset.sum_le_sum fun v hv => (hdegU_le T' t ht v (Finset.mem_sdiff.mp hv).1).trans (Nat.sub_le_sub_right (hdegM v) 1)).trans
            (by rw [Finset.sum_const, smul_eq_mul, Finset.card_sdiff, Finset.inter_eq_left.mpr Finset.inter_subset_left]))
      exact subcase1c_alg rfl hS's h2M hM1 hsM2 hc0 hc1 hc2
        (Finset.card_le_card fun _ hv => (Finset.mem_inter.mp hv).1) (Finset.card_le_card fun _ hv => (Finset.mem_inter.mp hv).1) hc_ge
        (h2E'.le.trans (Nat.add_le_add_left (hUle'.trans (hnb'.le.trans (Nat.add_le_add
          (Nat.add_le_add (hsum_M T' t0 (by simp [T'])) (hsplit t1 (by simp [T']))) (hsplit t2 (by simp [T']))))) _))

/-! #### Case 2: Triangle-Free Graphs (Neighborhood Split or Induced `C₅` Blow-up) -/
private lemma five_cycle_quad_ineq (a0 a1 a2 a3 a4 : ℕ) :
    4 * (a0 * a1 + a1 * a2 + a2 * a3 + a3 * a4 + a4 * a0) ≤ (a0 + a1 + a2 + a3 + a4) ^ 2 := by
  have aux : ∀ b0 b1 b2 b3 b4 : ℕ, b0 ≤ b1 → b0 ≤ b2 → b0 ≤ b3 → b0 ≤ b4 →
      4 * (b0 * b1 + b1 * b2 + b2 * b3 + b3 * b4 + b4 * b0) ≤ (b0 + b1 + b2 + b3 + b4) ^ 2 := by
    intro b0 b1 b2 b3 b4 h1 h2 h3 h4
    set x := (b1 : ℤ) - b0; set y := (b2 : ℤ) - b0; set z := (b3 : ℤ) - b0; set w := (b4 : ℤ) - b0
    have hx : 0 ≤ x := sub_nonneg.mpr (by exact_mod_cast h1); have hy : 0 ≤ y := sub_nonneg.mpr (by exact_mod_cast h2)
    have hz : 0 ≤ z := sub_nonneg.mpr (by exact_mod_cast h3); have hw : 0 ≤ w := sub_nonneg.mpr (by exact_mod_cast h4)
    have hid : ((b0 : ℤ) + b1 + b2 + b3 + b4) ^ 2 - 4 * ((b0 : ℤ) * b1 + b1 * b2 + b2 * b3 + b3 * b4 + b4 * b0) =
        5 * (b0 : ℤ) ^ 2 + 2 * b0 * (x + y + z + w) + (x + z - y - w) ^ 2 + 4 * x * w := by dsimp only [x, y, z, w]; ring
    exact Int.ofNat_le.mp (by push_cast; nlinarith [Nat.cast_nonneg (α := ℤ) b0, sq_nonneg (x + z - y - w)])
  obtain ⟨m, hm, hmin⟩ := Finset.exists_min_image ({a0, a1, a2, a3, a4} : Finset ℕ) id ⟨a0, by simp⟩
  have h0 := hmin a0 (by simp); have h1 := hmin a1 (by simp); have h2 := hmin a2 (by simp)
  have h3 := hmin a3 (by simp); have h4 := hmin a4 (by simp); simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact aux m a1 a2 a3 a4 h1 h2 h3 h4
  · linarith [aux m a2 a3 a4 a0 h2 h3 h4 h0]
  · linarith [aux m a3 a4 a0 a1 h3 h4 h0 h1]
  · linarith [aux m a4 a0 a1 a2 h4 h0 h1 h2]
  · linarith [aux m a0 a1 a2 a3 h0 h1 h2 h3]

private lemma star_case_trifree {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {s : ℕ}
    (h2k2 : Is2K2Free H) (hedge : ∀ u v, H.Adj u v → H.degree u + H.degree v ≤ s)
    (htrifree : ∀ a b c : V, H.Adj a b → H.Adj a c → ¬ H.Adj b c)
    (hc5_sum : ∀ f : Fin 5 → V, (∀ i j : Fin 5, H.Adj (f i) (f j) ↔ j = i + 1 ∨ i = j + 1) →
      ∑ i : Fin 5, H.degree (f i) ≤ 2 * s) : 4 * H.edgeFinset.card ≤ s ^ 2 := by
  by_cases hempty : H.edgeFinset.Nonempty
  · obtain ⟨e0, he0⟩ := hempty
    have hneV : (Finset.univ : Finset V).Nonempty := by induction e0 using Sym2.ind with | _ a _ => exact ⟨a, Finset.mem_univ a⟩
    obtain ⟨u0, _, hu0_max⟩ := Finset.exists_max_image (Finset.univ : Finset V) (fun v => H.degree v) hneV
    set M := H.degree u0; have hdegM : ∀ v, H.degree v ≤ M := fun v => hu0_max v (Finset.mem_univ v)
    set A := H.neighborFinset u0; have hAcard : A.card = M := H.card_neighborFinset_eq_degree (v := u0)
    set B := Finset.univ.filter fun v => v ≠ u0 ∧ ¬ H.Adj u0 v
    by_cases hBedge : ∃ v1 ∈ B, ∃ v2 ∈ B, H.Adj v1 v2
    · obtain ⟨v1, hv1B, v2, hv2B, hv12⟩ := hBedge
      have hAne : ∀ w1 w2, H.Adj w1 w2 → w1 ∈ B → w2 ∈ B → ∃ y ∈ A, H.Adj y w1 := fun w1 w2 hw12 hw1B hw2B => by
        by_contra hnone; push Not at hnone
        have hw1' := (Finset.mem_filter.mp hw1B).2; have hw2' := (Finset.mem_filter.mp hw2B).2
        have hsub : insert w1 A ⊆ H.neighborFinset w2 := fun z hz =>
          (Finset.mem_insert.mp hz).elim (fun hz1 => by rw [hz1]; exact (H.mem_neighborFinset w2 w1).mpr hw12.symm) fun hzA => by
            have huy := (H.mem_neighborFinset u0 z).mp hzA
            exact (h2k2.adj_snd huy hw12 hw1'.1.symm hw2'.1.symm (fun h => hw1'.2 (h ▸ huy)) (fun h => hw2'.2 (h ▸ huy))
              hw1'.2 hw2'.2).elim (fun h => absurd h (hnone z hzA)) fun h => (H.mem_neighborFinset w2 z).mpr h.symm
        have hc := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem fun h => hw1'.2 ((H.mem_neighborFinset u0 w1).mp h), hAcard, H.card_neighborFinset_eq_degree (v := w2)] at hc
        linarith [hdegM w2]
      obtain ⟨y1, hy1A, hy1v1⟩ := hAne v1 v2 hv12 hv1B hv2B; obtain ⟨y2, hy2A, hy2v2⟩ := hAne v2 v1 hv12.symm hv2B hv1B
      let f0 : Fin 5 → V := fun i => match i.val with | 0 => u0 | 1 => y1 | 2 => v1 | 3 => v2 | _ => y2
      have hf0 : ∀ i : Fin 5, H.Adj (f0 i) (f0 (i + 1)) := fun i => by
        fin_cases i
        · exact (H.mem_neighborFinset u0 y1).mp hy1A
        · exact hy1v1
        · exact hv12
        · exact hy2v2.symm
        · exact ((H.mem_neighborFinset u0 y2).mp hy2A).symm
      have hf_adj : ∀ i j : Fin 5, H.Adj (f0 i) (f0 j) ↔ j = i + 1 ∨ i = j + 1 := fun i j => by
        refine ⟨fun hab => ?_, fun h => h.elim (fun h1 => h1 ▸ hf0 i) (fun h2 => h2 ▸ (hf0 j).symm)⟩
        rcases fin5_cases_diff i j with rfl | rfl | rfl | rfl | rfl
        · exact absurd hab (H.loopless.irrefl _)
        · exact Or.inl rfl
        · exact absurd hab (htrifree (f0 (i + 1)) (f0 i) (f0 (i + 2)) (hf0 i).symm
            (by rw [show i + 2 = (i + 1) + 1 by fin_cases i <;> rfl]; exact hf0 (i + 1)))
        · exact absurd hab (htrifree (f0 (i + 4)) (f0 i) (f0 (i + 3))
            (by have h := hf0 (i + 4); rwa [show (i + 4) + 1 = i by fin_cases i <;> rfl] at h)
            (by have h := (hf0 (i + 3)).symm; rwa [show (i + 3) + 1 = i + 4 by fin_cases i <;> rfl] at h))
        · exact Or.inr (by fin_cases i <;> rfl)
      set Vpos : Finset V := Finset.univ.filter fun v => 0 < H.degree v
      let Vpart : Fin 5 → Finset V := fun i => Vpos.filter fun u => H.Adj u (f0 (i - 1)) ∧ H.Adj u (f0 (i + 1))
      have hpart_disj : ∀ i j : Fin 5, i ≠ j → Disjoint (Vpart i) (Vpart j) := fun i j hij =>
        Finset.disjoint_left.mpr fun u hui huj => by
          have hi := (Finset.mem_filter.mp hui).2; have hj := (Finset.mem_filter.mp huj).2
          rcases fin5_cases_diff i j with h | rfl | rfl | rfl | rfl
          · exact hij h.symm
          · exact htrifree u (f0 (i - 1)) (f0 (i + 1 - 1)) hi.1 hj.1 (by rw [show i + 1 - 1 = (i - 1) + 1 by fin_cases i <;> rfl]; exact hf0 _)
          · exact htrifree u (f0 (i + 2 + 1)) (f0 (i - 1)) hj.2 hi.1 (by rw [show i - 1 = (i + 2 + 1) + 1 by fin_cases i <;> rfl]; exact hf0 _)
          · exact htrifree u (f0 (i + 1)) (f0 (i + 3 - 1)) hi.2 hj.1 (by rw [show i + 3 - 1 = (i + 1) + 1 by fin_cases i <;> rfl]; exact hf0 _)
          · exact htrifree u (f0 (i + 4 - 1)) (f0 (i - 1)) hj.1 hi.1 (by rw [show i - 1 = (i + 4 - 1) + 1 by fin_cases i <;> rfl]; exact hf0 _)
      have hpart_cov : ∀ u ∈ Vpos, ∃ i : Fin 5, u ∈ Vpart i := fun u hu => by
        have hno_pair : ∀ i : Fin 5, ¬ (H.Adj u (f0 i) ∧ H.Adj u (f0 (i + 1))) := fun i ⟨h1, h2⟩ => htrifree u (f0 i) (f0 (i + 1)) h1 h2 (hf0 i)
        have hno_single : ∀ i : Fin 5, (∀ j : Fin 5, j ≠ i → ¬ H.Adj u (f0 j)) → False := fun i honly => by
          by_cases hui : H.Adj u (f0 i)
          · have he2 : H.Adj (f0 (i + 2)) (f0 (i + 3)) := by rw [show i + 3 = (i + 2) + 1 by fin_cases i <;> rfl]; exact hf0 (i + 2)
            have hna2 : ¬ H.Adj (f0 i) (f0 (i + 2)) := fun h => by rw [hf_adj] at h; fin_cases i <;> rcases h with h | h <;> cases h
            have hna3 : ¬ H.Adj (f0 i) (f0 (i + 3)) := fun h => by rw [hf_adj] at h; fin_cases i <;> rcases h with h | h <;> cases h
            exact (h2k2.adj_snd hui he2 (fun h => hna2 (h ▸ hui.symm)) (fun h => hna3 (h ▸ hui.symm))
              (fun h => hna3 (h ▸ he2)) (fun h => hna2 (h ▸ he2.symm))
              (honly (i + 2) (by fin_cases i <;> intro h <;> cases h)) (honly (i + 3) (by fin_cases i <;> intro h <;> cases h))).elim hna2 hna3
          · obtain ⟨w, hw⟩ := Finset.card_pos.mp (by rw [H.card_neighborFinset_eq_degree (v := u)]; exact (Finset.mem_filter.mp hu).2)
            have huw := (H.mem_neighborFinset u w).mp hw
            have hnou : ∀ j : Fin 5, ¬ H.Adj u (f0 j) := fun j => if h : j = i then h ▸ hui else honly j h
            have ⟨j, hnj0, hnj1⟩ : ∃ j : Fin 5, ¬ H.Adj w (f0 j) ∧ ¬ H.Adj w (f0 (j + 1)) := by
              by_contra hall; push Not at hall
              have hwn : ∀ a : Fin 5, ¬ (H.Adj w (f0 a) ∧ H.Adj w (f0 (a + 1))) := fun a ⟨h1, h2⟩ => htrifree w (f0 a) (f0 (a + 1)) h1 h2 (hf0 a)
              by_cases h0 : H.Adj w (f0 0)
              · exact hwn 4 ⟨hall 3 (fun h => hwn 2 ⟨hall 1 (fun h' => hwn 0 ⟨h0, h'⟩), h⟩), h0⟩
              · exact h0 (hall 4 (fun h => hwn 3 ⟨hall 2 (fun h' => hwn 1 ⟨hall 0 h0, h'⟩), h⟩))
            exact (h2k2.adj_snd huw (hf0 j) (fun h => hnou (j + 1) (h ▸ hf0 j)) (fun h => hnou j (h ▸ (hf0 j).symm))
              (fun h => hnou j (h ▸ huw)) (fun h => hnou (j + 1) (h ▸ huw)) (hnou j) (hnou (j + 1))).elim hnj0 hnj1
        let S : Finset (Fin 5) := Finset.univ.filter fun j => H.Adj u (f0 j)
        by_cases hS2 : 1 < S.card
        · obtain ⟨j1, hj1, j2, hj2, hne⟩ := Finset.one_lt_card.mp hS2
          have h1 := (Finset.mem_filter.mp hj1).2; have h2 := (Finset.mem_filter.mp hj2).2
          rcases fin5_cases_diff j1 j2 with hij | rfl | rfl | rfl | rfl
          · exact absurd hij.symm hne
          · exact absurd ⟨h1, h2⟩ (hno_pair j1)
          · exact ⟨j1 + 1, Finset.mem_filter.mpr ⟨hu, by simpa [add_sub_cancel_right] using h1, by rwa [show j1 + 1 + 1 = j1 + 2 by fin_cases j1 <;> rfl]⟩⟩
          · exact ⟨j1 + 4, Finset.mem_filter.mpr ⟨hu, by rwa [show j1 + 4 - 1 = j1 + 3 by fin_cases j1 <;> rfl], by rwa [show j1 + 4 + 1 = j1 by fin_cases j1 <;> rfl]⟩⟩
          · exact absurd ⟨h2, by rwa [show j1 + 4 + 1 = j1 by fin_cases j1 <;> rfl]⟩ (hno_pair (j1 + 4))
        · exfalso; by_cases hSe : S.Nonempty
          · obtain ⟨i, hi⟩ := hSe; refine hno_single i fun j hj hju => hj ?_
            obtain ⟨x, hx⟩ := Finset.card_eq_one.mp (le_antisymm (Nat.le_of_not_lt hS2) (Finset.card_pos.mpr ⟨i, hi⟩))
            exact (Finset.mem_singleton.mp (hx ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ j, hju⟩)).trans (Finset.mem_singleton.mp (hx ▸ hi)).symm
          · exact hno_single 0 fun j _ hju => hSe ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hju⟩⟩
      have hdeg_fi : ∀ i : Fin 5, (Vpart (i - 1)).card + (Vpart (i + 1)).card ≤ H.degree (f0 i) := fun i => by
        rw [← Finset.card_union_of_disjoint (hpart_disj _ _ (by fin_cases i <;> intro h <;> cases h)), ← H.card_neighborFinset_eq_degree (v := f0 i)]
        exact Finset.card_le_card fun u hu => (H.mem_neighborFinset _ _).mpr ((Finset.mem_union.mp hu).elim
          (fun h1 => by simpa [sub_add_cancel] using (Finset.mem_filter.mp h1).2.2.symm)
          (fun h2 => by simpa [add_sub_cancel_right] using (Finset.mem_filter.mp h2).2.1.symm))
      have hdeg_part : ∀ i : Fin 5, ∀ u ∈ Vpart i, H.degree u ≤ (Vpart (i - 1)).card + (Vpart (i + 1)).card := fun i u hu => by
        rw [← Finset.card_union_of_disjoint (hpart_disj _ _ (by fin_cases i <;> intro h <;> cases h)), ← H.card_neighborFinset_eq_degree (v := u)]
        refine Finset.card_le_card fun v hv => ?_
        have huv := (H.mem_neighborFinset u v).mp hv
        obtain ⟨j, hvj⟩ := hpart_cov v (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pos.mpr ⟨u, (H.mem_neighborFinset v u).mpr huv.symm⟩⟩)
        have hclose : j = i - 1 ∨ j = i + 1 := by
          have hu2 := (Finset.mem_filter.mp hu).2; have hv2 := (Finset.mem_filter.mp hvj).2
          rcases fin5_cases_diff i j with hij | rfl | rfl | rfl | rfl
          · exact absurd huv (htrifree (f0 (i + 1)) u v hu2.2.symm (hij ▸ hv2.2.symm))
          · exact Or.inr rfl
          · exact absurd huv (htrifree (f0 (i + 1)) u v hu2.2.symm (by rw [show i + 1 = i + 2 - 1 by fin_cases i <;> rfl]; exact hv2.1.symm))
          · exact absurd huv (htrifree (f0 (i - 1)) u v hu2.1.symm (by rw [show i - 1 = i + 3 + 1 by fin_cases i <;> rfl]; exact hv2.2.symm))
          · exact Or.inl (by fin_cases i <;> rfl)
        exact hclose.elim (fun h => h ▸ Finset.mem_union_left _ hvj) (fun h => h ▸ Finset.mem_union_right _ hvj)
      set a0 := (Vpart 0).card; set a1 := (Vpart 1).card; set a2 := (Vpart 2).card; set a3 := (Vpart 3).card; set a4 := (Vpart 4).card
      have hsum_le_s : a0 + a1 + a2 + a3 + a4 ≤ s := by
        have h1 := hc5_sum f0 hf_adj
        have h2 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hdeg_fi i
        have h3 : ∑ i : Fin 5, ((Vpart (i - 1)).card + (Vpart (i + 1)).card) = 2 * (a0 + a1 + a2 + a3 + a4) := by
          rw [fin5_sum]; change (a4 + a1) + (a0 + a2) + (a1 + a3) + (a2 + a4) + (a3 + a0) = _; ring
        linarith
      have h2E : 2 * H.edgeFinset.card ≤ 2 * (a0 * a1 + a1 * a2 + a2 * a3 + a3 * a4 + a4 * a0) := by
        rw [← H.sum_degrees_eq_twice_card_edges]
        have hzero : ∑ v ∈ Finset.univ \ Vpos, H.degree v = 0 := Finset.sum_eq_zero fun v hv => by
          by_contra hne; exact (Finset.mem_sdiff.mp hv).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.pos_of_ne_zero hne⟩)
        have hVeq : Vpos = Finset.univ.biUnion Vpart := by
          ext u; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]; exact ⟨hpart_cov u, fun ⟨i, hi⟩ => (Finset.mem_filter.mp hi).1⟩
        calc ∑ v : V, H.degree v = ∑ i : Fin 5, ∑ u ∈ Vpart i, H.degree u := by
              rw [← Finset.sum_biUnion (fun i _ j _ hij => hpart_disj i j hij), ← hVeq,
                ← add_zero (∑ v ∈ Vpos, H.degree v), ← hzero, ← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.subset_univ _)]
          _ ≤ ∑ i : Fin 5, ∑ _u ∈ Vpart i, ((Vpart (i - 1)).card + (Vpart (i + 1)).card) := Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun u hu => hdeg_part i u hu
          _ = 2 * (a0 * a1 + a1 * a2 + a2 * a3 + a3 * a4 + a4 * a0) := by
              simp only [Finset.sum_const, smul_eq_mul]; rw [fin5_sum]
              change a0 * (a4 + a1) + a1 * (a0 + a2) + a2 * (a1 + a3) + a3 * (a2 + a4) + a4 * (a3 + a0) = _; ring
      exact ((by linarith : 4 * H.edgeFinset.card ≤ 4 * (a0 * a1 + a1 * a2 + a2 * a3 + a3 * a4 + a4 * a0)).trans
        (five_cycle_quad_ineq a0 a1 a2 a3 a4)).trans (Nat.pow_le_pow_left hsum_le_s 2)
    · push Not at hBedge
      have hsub : H.edgeFinset ⊆ A.biUnion fun y => (H.neighborFinset y).image fun z => s(y, z) := fun e he => by
        induction e using Sym2.ind with | _ a b =>
        have hab := SimpleGraph.mem_edgeFinset.mp he; refine edge_in_nb_biUnion H u0 a b hab ?_
        by_contra h; push Not at h
        exact hBedge a (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.1, h.2.2.1⟩) b (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.2.1, h.2.2.2⟩) hab
      have hMs : M ≤ s := by
        induction e0 using Sym2.ind with | _ a b =>
        have hpos : 0 < M := lt_of_lt_of_le (Finset.card_pos.mpr ⟨b, (H.mem_neighborFinset a b).mpr (SimpleGraph.mem_edgeFinset.mp he0)⟩) (hdegM a)
        obtain ⟨y, hy⟩ := Finset.card_pos.mp (by rwa [hAcard]); linarith [hedge u0 y ((H.mem_neighborFinset u0 y).mp hy)]
      have hE : H.edgeFinset.card ≤ M * (s - M) :=
        calc H.edgeFinset.card ≤ ∑ y ∈ A, ((H.neighborFinset y).image fun z => s(y, z)).card := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
          _ ≤ ∑ _y ∈ A, (s - M) := Finset.sum_le_sum fun y hy => Finset.card_image_le.trans (by
              rw [H.card_neighborFinset_eq_degree (v := y)]
              exact Nat.le_sub_of_add_le (by linarith [hedge u0 y ((H.mem_neighborFinset u0 y).mp hy)]))
          _ = M * (s - M) := by simp [hAcard]
      have hz := Int.ofNat_le.mpr hE; rw [Nat.cast_mul, Nat.cast_sub hMs] at hz
      exact Int.ofNat_le.mp (by exact_mod_cast (by nlinarith [sq_nonneg (2 * (M : ℤ) - s)] : (4 * H.edgeFinset.card : ℤ) ≤ (s : ℤ) ^ 2))
  · rw [Finset.not_nonempty_iff_eq_empty.mp hempty, Finset.card_empty]; exact Nat.zero_le _

/-! ### Reduction from `G` to `H = G[R]` and Proof of `erdos_934.variants.h_two` -/
private lemma c5_indep_le_two (S : Finset (Fin 5)) (hind : ∀ i ∈ S, ∀ j ∈ S, ¬ (j = i + 1 ∨ i = j + 1)) : S.card ≤ 2 := by
  have hpair : ∀ i : Fin 5, (if i ∈ S then 1 else 0) + (if i + 1 ∈ S then 1 else 0) ≤ 1 := fun i => by
    by_cases h1 : i ∈ S <;> by_cases h2 : i + 1 ∈ S <;> first | exact absurd (Or.inl rfl) (hind i h1 (i + 1) h2) | simp [h1, h2]
  have hsum : ∑ i : Fin 5, ((if i ∈ S then 1 else 0) + (if i + 1 ∈ S then 1 else 0)) ≤ 5 := (Finset.sum_le_sum fun i _ => hpair i).trans (by simp)
  have hcard : S.card = ∑ i : Fin 5, if i ∈ S then 1 else 0 := by rw [sum_ite_one_eq_card]; congr 1; ext i; simp
  have h2 : ∑ i : Fin 5, ((if i ∈ S then 1 else 0) + (if i + 1 ∈ S then 1 else 0)) = 2 * S.card := by
    rw [hcard, fin5_sum, fin5_sum]
    set c0 := if (0 : Fin 5) ∈ S then 1 else 0; set c1 := if (1 : Fin 5) ∈ S then 1 else 0
    set c2 := if (2 : Fin 5) ∈ S then 1 else 0; set c3 := if (3 : Fin 5) ∈ S then 1 else 0; set c4 := if (4 : Fin 5) ∈ S then 1 else 0
    change (c0 + c1) + (c1 + c2) + (c2 + c3) + (c3 + c4) + (c4 + c0) = 2 * (c0 + c1 + c2 + c3 + c4); ring
  linarith
private lemma cgtt_bound {n d : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v ≤ d) (hno : ¬ HasFarEdges G 2) : 4 * G.edgeFinset.card ≤ 5 * d ^ 2 := by
  classical
  by_cases hne : (Finset.univ : Finset (Fin n)).Nonempty
  · have h2k2G : Is2K2Free G := fun u v w x huv hwx => by
      by_contra h; push Not at h
      exact hno (hasFarEdges_two_iff.mpr ⟨u, v, w, x, huv, hwx, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩)
    obtain ⟨x, _, hxmax⟩ := Finset.exists_max_image Finset.univ (fun v => G.degree v) hne
    set s := G.degree x; have hdegs : ∀ v, G.degree v ≤ s := fun v => hxmax v (Finset.mem_univ v)
    set N := G.neighborFinset x; have hNcard : N.card = s := G.card_neighborFinset_eq_degree (v := x)
    set R := Finset.univ.filter fun v => v ≠ x ∧ ¬ G.Adj x v; let H : SimpleGraph ↥R := G.induce (R : Set (Fin n))
    have hEsplit : G.edgeFinset.card ≤ s ^ 2 + H.edgeFinset.card := by
      let EN := N.biUnion fun y => (G.neighborFinset y).image fun z => s(y, z); let ER := H.edgeFinset.image (Sym2.map Subtype.val)
      have hsub : G.edgeFinset ⊆ EN ∪ ER := fun e he => by
        induction e using Sym2.ind with | _ a b =>
        have hab := SimpleGraph.mem_edgeFinset.mp he
        by_cases h : a = x ∨ b = x ∨ G.Adj x a ∨ G.Adj x b
        · exact Finset.mem_union_left _ (edge_in_nb_biUnion G x a b hab h)
        · push Not at h; exact Finset.mem_union_right _ (Finset.mem_image.mpr
            ⟨s(⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.1, h.2.2.1⟩⟩,
               ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.2.1, h.2.2.2⟩⟩), SimpleGraph.mem_edgeFinset.mpr hab, rfl⟩)
      have hEN : EN.card ≤ s ^ 2 :=
        calc EN.card ≤ ∑ y ∈ N, ((G.neighborFinset y).image fun z => s(y, z)).card := Finset.card_biUnion_le
          _ ≤ ∑ _y ∈ N, s := Finset.sum_le_sum fun y _ => Finset.card_image_le.trans (by rw [G.card_neighborFinset_eq_degree (v := y)]; exact hdegs y)
          _ = s ^ 2 := by simp [hNcard, sq]
      exact (Finset.card_le_card hsub).trans ((Finset.card_union_le EN ER).trans (Nat.add_le_add hEN Finset.card_image_le))
    let D : ↥R → Finset (Fin n) := fun u => N \ G.neighborFinset u.val
    have hD_deg : ∀ u : ↥R, H.degree u ≤ (D u).card := fun u => by
      have hHR : H.degree u = (G.neighborFinset u.val ∩ R).card := by
        rw [← H.card_neighborFinset_eq_degree (v := u)]
        exact Finset.card_bij (fun w _ => w.val)
          (fun w hw => Finset.mem_inter.mpr ⟨(G.mem_neighborFinset u.val w.val).mpr ((H.mem_neighborFinset u w).mp hw), w.2⟩) (fun _ _ _ _ h => Subtype.ext h)
          (fun z hz => ⟨⟨z, (Finset.mem_inter.mp hz).2⟩, (H.mem_neighborFinset u _).mpr ((G.mem_neighborFinset u.val z).mp (Finset.mem_inter.mp hz).1), rfl⟩)
      have hdisj : Disjoint (G.neighborFinset u.val ∩ N) (G.neighborFinset u.val ∩ R) :=
        Finset.disjoint_left.mpr fun z h1 h2 => (Finset.mem_filter.mp (Finset.mem_inter.mp h2).2).2.2 ((G.mem_neighborFinset x z).mp (Finset.mem_inter.mp h1).2)
      have hsum_u : (G.neighborFinset u.val ∩ N).card + H.degree u ≤ G.degree u.val := by
        rw [hHR, ← Finset.card_union_of_disjoint hdisj, ← G.card_neighborFinset_eq_degree (v := u.val)]
        exact Finset.card_le_card (Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left)
      have hNs : (G.neighborFinset u.val ∩ N).card + (D u).card = s := by
        have hd : Disjoint (G.neighborFinset u.val ∩ N) (D u) := Finset.disjoint_left.mpr fun z h1 h2 => (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).1
        rw [← Finset.card_union_of_disjoint hd, ← hNcard]; congr 1; ext z
        simp only [D, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; by_cases hz : z ∈ G.neighborFinset u.val <;> simp [hz]
      linarith [hdegs u.val]
    have hD_disj : ∀ u v : ↥R, H.Adj u v → Disjoint (D u) (D v) := fun u v huv =>
      Finset.disjoint_left.mpr fun y hyu hyv => by
        have hyN := (G.mem_neighborFinset x y).mp (Finset.mem_sdiff.mp hyu).1
        have huR := (Finset.mem_filter.mp u.2).2; have hvR := (Finset.mem_filter.mp v.2).2; have huvG : G.Adj u.val v.val := huv
        exact (h2k2G.adj_snd hyN huvG huR.1.symm hvR.1.symm (fun h => huR.2 (h ▸ hyN)) (fun h => hvR.2 (h ▸ hyN)) huR.2 hvR.2).elim
          (fun h => (Finset.mem_sdiff.mp hyu).2 ((G.mem_neighborFinset u.val y).mpr h.symm))
          (fun h => (Finset.mem_sdiff.mp hyv).2 ((G.mem_neighborFinset v.val y).mpr h.symm))
    have h2k2H : Is2K2Free H := fun u v w z huv hwz => by
      by_contra h; push Not at h
      exact (h2k2G.adj_of_disj huv hwz (mt Subtype.ext h.1) (mt Subtype.ext h.2.1) (mt Subtype.ext h.2.2.1) (mt Subtype.ext h.2.2.2.1)).elim
        h.2.2.2.2.1 fun r => r.elim h.2.2.2.2.2.1 fun r => r.elim h.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2
    have hedge : ∀ u v : ↥R, H.Adj u v → H.degree u + H.degree v ≤ s := fun u v huv =>
      calc H.degree u + H.degree v ≤ (D u ∪ D v).card := by rw [Finset.card_union_of_disjoint (hD_disj u v huv)]; exact Nat.add_le_add (hD_deg u) (hD_deg v)
        _ ≤ N.card := Finset.card_le_card (Finset.union_subset Finset.sdiff_subset Finset.sdiff_subset)
        _ = s := hNcard
    have htri : ∀ a b c : ↥R, H.Adj a b → H.Adj a c → H.Adj b c → H.degree a + H.degree b + H.degree c ≤ s := fun a b c hab hac hbc =>
      calc H.degree a + H.degree b + H.degree c ≤ (D a ∪ D b ∪ D c).card := by
            rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hD_disj a c hac, hD_disj b c hbc⟩), Finset.card_union_of_disjoint (hD_disj a b hab)]
            exact Nat.add_le_add (Nat.add_le_add (hD_deg a) (hD_deg b)) (hD_deg c)
        _ ≤ N.card := Finset.card_le_card (Finset.union_subset (Finset.union_subset Finset.sdiff_subset Finset.sdiff_subset) Finset.sdiff_subset)
        _ = s := hNcard
    have hc5 : ∀ f : Fin 5 → ↥R, (∀ i j : Fin 5, H.Adj (f i) (f j) ↔ j = i + 1 ∨ i = j + 1) → ∑ i : Fin 5, H.degree (f i) ≤ 2 * s := fun f hfadj =>
      calc ∑ i : Fin 5, H.degree (f i) ≤ ∑ i : Fin 5, (D (f i)).card := Finset.sum_le_sum fun i _ => hD_deg (f i)
        _ = ∑ i : Fin 5, ∑ y ∈ N, if y ∈ D (f i) then 1 else 0 := Finset.sum_congr rfl fun i _ => by
            rw [sum_ite_one_eq_card]; congr 1; ext y; simp only [Finset.mem_filter]; exact ⟨fun hy => ⟨(Finset.mem_sdiff.mp hy).1, hy⟩, fun ⟨_, hy⟩ => hy⟩
        _ = ∑ y ∈ N, ∑ i : Fin 5, if y ∈ D (f i) then 1 else 0 := Finset.sum_comm
        _ ≤ ∑ _y ∈ N, 2 := Finset.sum_le_sum fun y _ => by
            rw [sum_ite_one_eq_card]; exact c5_indep_le_two _ fun i hi j hj hcl =>
              Finset.disjoint_left.mp (hD_disj (f i) (f j) ((hfadj i j).mpr hcl)) (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
        _ = 2 * s := by simp [hNcard, mul_comm]
    have h4H : 4 * H.edgeFinset.card ≤ s ^ 2 := by
      by_cases ht : ∃ a b c : ↥R, H.Adj a b ∧ H.Adj a c ∧ H.Adj b c
      · exact star_case_triangle h2k2H hedge htri ht
      · push Not at ht; exact star_case_trifree h2k2H hedge ht hc5
    exact (by linarith : 4 * G.edgeFinset.card ≤ 5 * s ^ 2).trans (Nat.mul_le_mul_left 5 (Nat.pow_le_pow_left (hdeg x) 2))
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hempty : G.edgeFinset = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun e _ => by
      induction e using Sym2.ind with | _ a _ => have : a ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ a; rw [hne] at this; exact Finset.notMem_empty a this
    rw [hempty, Finset.card_empty]; exact Nat.zero_le _

/-- Erdos Problem 934 (`h_two`, Chung-Gyarfas-Tuza-Trotter 1990): `4 * h 2 d ≤ 5 * d ^ 2 + 4`, equality for even `d`. -/
theorem erdos_934.variants.h_two :
    (∀ d : ℕ, 4 * h 2 d ≤ 5 * d ^ 2 + 4) ∧ ∀ d : ℕ, Even d → 4 * h 2 d = 5 * d ^ 2 + 4 := by
  have hup : ∀ d : ℕ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], (∀ v, G.degree v ≤ d) → ¬ HasFarEdges G 2 → G.edgeFinset.card < 5 * d ^ 2 / 4 + 1 :=
    fun d _ G _ hdeg hno => Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le (by norm_num)).mpr (by linarith [cgtt_bound G hdeg hno]))
  have hupper : ∀ d : ℕ, 4 * h 2 d ≤ 5 * d ^ 2 + 4 := fun d => by
    have h1 : h 2 d ≤ 5 * d ^ 2 / 4 + 1 := Nat.sInf_le (mem_h_set_of_bound (hup d)); have h2 := Nat.mul_div_le (5 * d ^ 2) 4; linarith
  refine ⟨hupper, fun d ⟨k, hk⟩ => ?_⟩
  subst hk; obtain ⟨hdeg, hcard, hno⟩ := c5Fin_props k
  have hge : 5 * k ^ 2 + 1 ≤ h 2 (k + k) := succ_le_h_of_witness (hup (k + k)) (c5Fin k) (fun v => by rw [hdeg]; linarith) (le_of_eq hcard.symm) hno
  have h4 : 4 * (5 * k ^ 2 + 1) = 5 * (k + k) ^ 2 + 4 := by ring
  exact le_antisymm (hupper (k + k)) (by linarith)
end Erdos934
