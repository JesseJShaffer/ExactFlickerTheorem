import Goldbach.Research.AdditionalProofs.PegBoard35_37_Erdos629PropertyBAndNTwo
import Mathlib.Tactic.Ring

/-!
# Peg Board Point #36 — Erdős Problem 629 (`2 ^ (k - 1) < n k < k ^ 2 * 2 ^ (k + 2)`)

Unconditional pure-discrete (pure `ℕ`, zero `ℝ`/`ℂ`) Lean 4.36 proof matching upstream:
- `FormalConjectures/ErdosProblems/629.lean :: Erdos629.erdos_629.variants.ert_bounds`

Proof overview:
- `k = 1`: `n 1 = 2` directly from `⊤ : SimpleGraph (Fin 2)` and `isKChoosable_of_card_le`.
- `k = 2`: `n 2 = 6` directly from `erdos_629.variants.n_two`.
- `k ≥ 3`: via `erdos_629.variants.property_b` (`m₀ ≤ n k ≤ 2 * m₀`):
  1. Lower bound `2 ^ (k - 1) < m₀`: union bound over monochromatic colorings `Bad e` of size
     `2 * 2 ^ (N - k)`, strict because the all-`0` coloring lies in `Bad e₁ ∩ Bad e₂` for any
     two distinct edges.
  2. Upper bound `m₀ < k ^ 2 * 2 ^ (k + 1)`: pure-`ℕ` counting over `M`-tuples of `k`-subsets of
     `Fin (2 * k ^ 2)` with `M = 4 * ((2 * k ^ 2) / 5 + 1) * 2 ^ k`, using pure-`ℕ` convexity of
     `x ↦ x.choose k`, a Weierstrass falling-factorial bound `3 * (2k²).choose k ≤ 2^(k+2) * (k²).choose k`,
     Bernoulli's inequality `5 * (2s - 3)^s ≤ 2 * (2s)^s`, and `512 < 625`.
-/

namespace Erdos629

open SimpleGraph

/-! ### Base case `k = 1` -/

private lemma n_one_eq_two : n 1 = 2 := by
  have hcol : (⊤ : SimpleGraph (Fin 2)).Colorable 2 :=
    ⟨Coloring.mk id (fun huv => huv)⟩
  have hnot1 : ¬ (⊤ : SimpleGraph (Fin 2)).IsKChoosable 1 := by
    intro hch
    rcases hch (fun _ => {0}) (fun _ => Finset.card_singleton 0) with ⟨C, hC⟩
    have h0 : C 0 = 0 := Finset.mem_singleton.mp (hC 0)
    have h1 : C 1 = 0 := Finset.mem_singleton.mp (hC 1)
    have hadj : (⊤ : SimpleGraph (Fin 2)).Adj 0 1 := by
      intro h01
      cases congrArg Fin.val h01
    exact C.valid hadj (h0.trans h1.symm)
  have hlt1 : 1 < (⊤ : SimpleGraph (Fin 2)).listChromaticNumber :=
    lt_listChromaticNumber_of_not_isKChoosable hnot1
  have hupper : n 1 ≤ 2 := n_le (⊤ : SimpleGraph (Fin 2)) hcol hlt1
  have hne : {m : ℕ | ∃ G : SimpleGraph (Fin m), G.Colorable 2 ∧ 1 < G.listChromaticNumber}.Nonempty :=
    ⟨2, ⊤, hcol, hlt1⟩
  rcases Nat.sInf_mem hne with ⟨G, _, hGlist⟩
  have hlower : 2 ≤ n 1 := by
    by_contra hlt
    exact not_isKChoosable_of_lt_listChromaticNumber hGlist
      (isKChoosable_of_card_le G (Nat.lt_succ_iff.mp (Nat.not_le.mp hlt)))
  exact Nat.le_antisymm hupper hlower

/-! ### Lower bound `2 ^ (k - 1) < m₀` for `k ≥ 2` -/

private lemma fin2_cases_eq (t : Fin 2) : t = 0 ∨ t = 1 := by
  rcases t with ⟨v, hv⟩
  match v with
  | 0 => exact Or.inl rfl
  | 1 => exact Or.inr rfl
  | v + 2 => exact absurd hv (Nat.not_lt.mpr (Nat.le_add_left 2 v))

private lemma card_const_on_finset {N k : ℕ} (e : Finset (Fin N)) (he : e.card = k) (b : Fin 2) :
    (Finset.univ.filter (fun c : Fin N → Fin 2 => ∀ v ∈ e, c v = b)).card = 2 ^ (N - k) := by
  let S := Finset.univ.filter (fun c : Fin N → Fin 2 => ∀ v ∈ e, c v = b)
  let extFun : ({v : Fin N // v ∉ e} → Fin 2) → (Fin N → Fin 2) := fun g v =>
    if hv : v ∈ e then b else g ⟨v, hv⟩
  have hinj : Function.Injective extFun := by
    intro g₁ g₂ hEq
    funext ⟨v, hv⟩
    have hv' := congrFun hEq v
    simp only [extFun, hv, ↓reduceDIte] at hv'
    exact hv'
  have hS_eq : S = Finset.univ.image extFun := by
    ext c
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hc
      refine ⟨fun x => c x.1, ?_⟩
      funext v
      by_cases hv : v ∈ e
      · simp only [extFun, hv, ↓reduceDIte, hc v hv]
      · simp only [extFun, hv, ↓reduceDIte]
    · rintro ⟨g, rfl⟩ v hv
      simp only [extFun, hv, ↓reduceDIte]
  have hcard_sub : Fintype.card {v : Fin N // v ∉ e} = N - k := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, he]
  change S.card = 2 ^ (N - k)
  rw [hS_eq, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fun,
    Fintype.card_fin, hcard_sub]

private lemma hypergraph_two_colorable_of_card_le {k N : ℕ} (hk : 2 ≤ k)
    (H : Finset (Finset (Fin N))) (hu : H.IsUniform k) (hcard : H.card ≤ 2 ^ (k - 1)) :
    H.HypergraphColorable 2 := by
  by_cases h0 : H.card = 0
  · refine ⟨fun _ => 0, fun e he => ?_⟩
    rw [Finset.card_eq_zero.mp h0] at he
    exact absurd he (Finset.notMem_empty e)
  · by_cases h1 : H.card = 1
    · rcases Finset.card_eq_one.mp h1 with ⟨e₀, rfl⟩
      have he₀_card : e₀.card = k := hu e₀ (Finset.mem_singleton_self e₀)
      have he₀_ne : e₀.Nonempty :=
        Finset.card_pos.mp (by rw [he₀_card]; exact Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hk)
      rcases he₀_ne with ⟨x, hx⟩
      have her_pos : 0 < (e₀.erase x).card := by
        rw [Finset.card_erase_of_mem hx, he₀_card]
        exact Nat.sub_pos_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self 1) hk)
      rcases Finset.card_pos.mp her_pos with ⟨y, hy⟩
      refine ⟨fun v => if v = x then 0 else 1, fun e he => ?_⟩
      rw [Finset.mem_singleton.mp he]
      refine ⟨x, hx, y, Finset.mem_of_mem_erase hy, ?_⟩
      have hyne : y ≠ x := (Finset.mem_erase.mp hy).1
      simp only [↓reduceIte, hyne]
      intro h01
      cases congrArg Fin.val h01
    · have h2 : 2 ≤ H.card := by
        cases hH : H.card with
        | zero => exact absurd hH h0
        | succ a =>
          cases a with
          | zero => exact absurd hH h1
          | succ b => exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le b))
      have hHne : H.Nonempty := Finset.card_pos.mp (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) h2)
      rcases hHne with ⟨e₁, he₁⟩
      have hkn : k ≤ N := by
        calc
          k = e₁.card := (hu e₁ he₁).symm
          _ ≤ (Finset.univ : Finset (Fin N)).card := Finset.card_le_univ e₁
          _ = N := by simp
      have her_ne : (H.erase e₁).Nonempty := by
        apply Finset.card_pos.mp
        rw [Finset.card_erase_of_mem he₁]
        exact Nat.sub_pos_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self 1) h2)
      rcases her_ne with ⟨e₂, he₂⟩
      let Bad : Finset (Fin N) → Finset (Fin N → Fin 2) := fun e =>
        Finset.univ.filter (fun c => (∀ v ∈ e, c v = 0) ∨ (∀ v ∈ e, c v = 1))
      have hBad_card : ∀ e ∈ H, (Bad e).card = 2 * 2 ^ (N - k) := by
        intro e he
        let B0 := Finset.univ.filter (fun c : Fin N → Fin 2 => ∀ v ∈ e, c v = 0)
        let B1 := Finset.univ.filter (fun c : Fin N → Fin 2 => ∀ v ∈ e, c v = 1)
        have hBeq : Bad e = B0 ∪ B1 := by
          ext c
          simp [Bad, B0, B1]
        have hBdisj : Disjoint B0 B1 := by
          rw [Finset.disjoint_left]
          intro c hc0 hc1
          have hene : e.Nonempty := Finset.card_pos.mp
            (by rw [hu e he]; exact Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hk)
          rcases hene with ⟨v, hv⟩
          have h0v : c v = 0 := (Finset.mem_filter.mp hc0).2 v hv
          have h1v : c v = 1 := (Finset.mem_filter.mp hc1).2 v hv
          cases congrArg Fin.val (h0v.symm.trans h1v)
        rw [hBeq, Finset.card_union_of_disjoint hBdisj, card_const_on_finset e (hu e he) 0,
          card_const_on_finset e (hu e he) 1, Nat.two_mul]
      let c₀ : Fin N → Fin 2 := fun _ => 0
      have hc₀_in1 : c₀ ∈ Bad e₁ :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl fun _ _ => rfl⟩
      have hc₀_in2 : c₀ ∈ (H.erase e₁).biUnion Bad :=
        Finset.mem_biUnion.mpr ⟨e₂, he₂,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl fun _ _ => rfl⟩⟩
      have hinter_pos : 0 < (Bad e₁ ∩ (H.erase e₁).biUnion Bad).card :=
        Finset.card_pos.mpr ⟨c₀, Finset.mem_inter.mpr ⟨hc₀_in1, hc₀_in2⟩⟩
      have hstrict : (H.biUnion Bad).card < ∑ e ∈ H, (Bad e).card := by
        have hsplit : H.biUnion Bad = Bad e₁ ∪ (H.erase e₁).biUnion Bad := by
          conv_lhs => rw [← Finset.insert_erase he₁, Finset.biUnion_insert]
        have hsum_split : ∑ e ∈ H, (Bad e).card = (Bad e₁).card + ∑ e ∈ H.erase e₁, (Bad e).card :=
          (Finset.add_sum_erase H (fun e => (Bad e).card) he₁).symm
        have hci := Finset.card_union_add_card_inter (Bad e₁) ((H.erase e₁).biUnion Bad)
        have hlt1 : (H.biUnion Bad).card < (Bad e₁).card + ((H.erase e₁).biUnion Bad).card := by
          rw [hsplit]
          calc
            (Bad e₁ ∪ (H.erase e₁).biUnion Bad).card
                < (Bad e₁ ∪ (H.erase e₁).biUnion Bad).card +
                  (Bad e₁ ∩ (H.erase e₁).biUnion Bad).card := Nat.lt_add_of_pos_right hinter_pos
            _ = (Bad e₁).card + ((H.erase e₁).biUnion Bad).card := hci
        calc
          (H.biUnion Bad).card < (Bad e₁).card + ((H.erase e₁).biUnion Bad).card := hlt1
          _ ≤ (Bad e₁).card + ∑ e ∈ H.erase e₁, (Bad e).card :=
                Nat.add_le_add_left Finset.card_biUnion_le _
          _ = ∑ e ∈ H, (Bad e).card := hsum_split.symm
      have hsum_le : ∑ e ∈ H, (Bad e).card ≤ (Finset.univ : Finset (Fin N → Fin 2)).card := by
        have hpow : 2 ^ (k - 1) * (2 * 2 ^ (N - k)) = 2 ^ N := by
          have hk1 : (k - 1) + 1 = k := Nat.sub_add_cancel (Nat.le_trans (Nat.le_succ 1) hk)
          calc
            2 ^ (k - 1) * (2 * 2 ^ (N - k))
                = (2 ^ (k - 1) * 2) * 2 ^ (N - k) := (Nat.mul_assoc _ _ _).symm
            _ = 2 ^ ((k - 1) + 1) * 2 ^ (N - k) := by rw [Nat.pow_succ]
            _ = 2 ^ k * 2 ^ (N - k) := by rw [hk1]
            _ = 2 ^ (k + (N - k)) := (Nat.pow_add 2 k (N - k)).symm
            _ = 2 ^ N := by rw [Nat.add_sub_of_le hkn]
        calc
          ∑ e ∈ H, (Bad e).card = ∑ _e ∈ H, (2 * 2 ^ (N - k)) := Finset.sum_congr rfl hBad_card
          _ = H.card * (2 * 2 ^ (N - k)) := by simp
          _ ≤ 2 ^ (k - 1) * (2 * 2 ^ (N - k)) := Nat.mul_le_mul_right _ hcard
          _ = 2 ^ N := hpow
          _ = (Finset.univ : Finset (Fin N → Fin 2)).card := by
                rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
      have hlt_univ : (H.biUnion Bad).card < (Finset.univ : Finset (Fin N → Fin 2)).card :=
        Nat.lt_of_lt_of_le hstrict hsum_le
      have hgood_ne : ((Finset.univ : Finset (Fin N → Fin 2)) \ H.biUnion Bad).Nonempty := by
        rw [Finset.sdiff_nonempty]
        intro hsub
        exact Nat.not_lt_of_ge (Finset.card_le_card hsub) hlt_univ
      rcases hgood_ne with ⟨c, hc⟩
      rw [Finset.mem_sdiff] at hc
      refine ⟨c, fun e he => ?_⟩
      have hc_not : c ∉ Bad e := fun hmem => hc.2 (Finset.mem_biUnion.mpr ⟨e, he, hmem⟩)
      simp only [Bad, Finset.mem_filter, Finset.mem_univ, true_and, not_or, not_forall] at hc_not
      rcases hc_not.1 with ⟨x, hx, hcx⟩
      rcases hc_not.2 with ⟨y, hy, hcy⟩
      have hcx1 : c x = 1 := (fin2_cases_eq (c x)).resolve_left hcx
      have hcy0 : c y = 0 := (fin2_cases_eq (c y)).resolve_right hcy
      refine ⟨x, hx, y, hy, ?_⟩
      rw [hcx1, hcy0]
      intro h10
      cases congrArg Fin.val h10

private lemma two_pow_lt_minChromaticEdges {k : ℕ} (hk : 2 ≤ k) :
    2 ^ (k - 1) < (Hypergraph.minChromaticEdges k 3).toNat := by
  rcases exists_nonTwoColorable_minChromaticEdges hk with ⟨N, H, hu, hnc, hcard⟩
  rw [← hcard]
  by_contra hle
  exact hnc (hypergraph_two_colorable_of_card_le hk H hu (Nat.not_lt.mp hle))

/-! ### Pure-`ℕ` inequalities for the upper bound `m₀ < k ^ 2 * 2 ^ (k + 1)` (`k ≥ 3`) -/

private lemma choose_add_choose_mono (k x y : ℕ) (hxy : x ≤ y) :
    (x + 1).choose k + y.choose k ≤ x.choose k + (y + 1).choose k := by
  cases k with
  | zero => simp
  | succ r =>
    rw [Nat.choose_succ_succ x r, Nat.choose_succ_succ y r]
    have hle : x.choose r ≤ y.choose r := Nat.choose_le_choose r hxy
    have h1 : x.choose r + (x.choose (r + 1) + y.choose (r + 1)) ≤
        y.choose r + (x.choose (r + 1) + y.choose (r + 1)) :=
      Nat.add_le_add_right hle _
    calc
      x.choose r + x.choose (r + 1) + y.choose (r + 1)
          = x.choose r + (x.choose (r + 1) + y.choose (r + 1)) := Nat.add_assoc _ _ _
      _ ≤ y.choose r + (x.choose (r + 1) + y.choose (r + 1)) := h1
      _ = x.choose (r + 1) + (y.choose r + y.choose (r + 1)) := by
            rw [Nat.add_left_comm]

private lemma two_mul_choose_le_symm (k m : ℕ) :
    ∀ d : ℕ, d ≤ m → 2 * m.choose k ≤ (m - d).choose k + (m + d).choose k
  | 0, _ => by simp [Nat.two_mul]
  | d + 1, hd => by
    have ih := two_mul_choose_le_symm k m d (Nat.le_of_succ_le hd)
    have hsub : (m - (d + 1)) + 1 = m - d := by
      have h1 : m - (d + 1) = (m - d) - 1 := Nat.sub_sub m d 1
      have hpos : 1 ≤ m - d := Nat.sub_pos_of_lt hd
      rw [h1, Nat.sub_add_cancel hpos]
    have hxy : m - (d + 1) ≤ m + d :=
      Nat.le_trans (Nat.sub_le m (d + 1)) (Nat.le_add_right m d)
    have hstep := choose_add_choose_mono k (m - (d + 1)) (m + d) hxy
    rw [hsub] at hstep
    exact Nat.le_trans ih hstep

private lemma two_mul_choose_le_add_choose (k m a : ℕ) (ha : a ≤ 2 * m) :
    2 * m.choose k ≤ a.choose k + (2 * m - a).choose k := by
  by_cases ham : a ≤ m
  · have h1 := two_mul_choose_le_symm k m (m - a) (Nat.sub_le m a)
    have hleft : m - (m - a) = a := Nat.sub_sub_self ham
    have hright : m + (m - a) = 2 * m - a := by
      rw [Nat.two_mul, Nat.add_sub_assoc ham m]
    rw [hleft, hright] at h1
    exact h1
  · have hma : m ≤ a := Nat.le_of_lt (Nat.not_le.mp ham)
    have hd : a - m ≤ m := by
      have h1 : a - m + m ≤ m + m := by
        rw [Nat.sub_add_cancel hma, ← Nat.two_mul]
        exact ha
      exact Nat.le_of_add_le_add_right h1
    have h1 := two_mul_choose_le_symm k m (a - m) hd
    have hleft : m - (a - m) = 2 * m - a := by
      have hadd : m - (a - m) + a = 2 * m := by
        calc
          m - (a - m) + a = m - (a - m) + ((a - m) + m) := by rw [Nat.sub_add_cancel hma]
          _ = (m - (a - m) + (a - m)) + m := (Nat.add_assoc _ _ _).symm
          _ = m + m := by rw [Nat.sub_add_cancel hd]
          _ = 2 * m := (Nat.two_mul m).symm
      rw [← hadd, Nat.add_sub_cancel]
    have hright : m + (a - m) = a := by rw [Nat.add_comm, Nat.sub_add_cancel hma]
    rw [hleft, hright, Nat.add_comm] at h1
    exact h1

private lemma prod_weierstrass_step {k m : ℕ} (hk : 1 ≤ k) (hm : m < k) :
    let B := 2 * k ^ 2 - k
    (2 * B - (m + 1) * m) * (2 * k ^ 2 - m) * B ≤
      (2 * B - m * (m - 1)) * (2 * k ^ 2 - 2 * m) * B := by
  intro B
  have hk_le_sq : k ≤ k ^ 2 := by
    calc
      k = k * 1 := (Nat.mul_one k).symm
      _ ≤ k * k := Nat.mul_le_mul_left k hk
      _ = k ^ 2 := (sq k).symm
  have h2k_le_2sq : 2 * k ≤ 2 * k ^ 2 := Nat.mul_le_mul_left 2 hk_le_sq
  have hk_le_B : k ≤ B := by
    have h1 : k + k ≤ 2 * k ^ 2 := by rw [← Nat.two_mul]; exact h2k_le_2sq
    exact Nat.le_sub_of_add_le h1
  have hm_le_k : m ≤ k := Nat.le_of_lt hm
  have hm_le_B : m ≤ B := Nat.le_trans hm_le_k hk_le_B
  have hB_le_bm : B ≤ 2 * k ^ 2 - m := Nat.sub_le_sub_left hm_le_k (2 * k ^ 2)
  have h2m_le_2sq : 2 * m ≤ 2 * k ^ 2 := Nat.le_trans (Nat.mul_le_mul_left 2 hm_le_k) h2k_le_2sq
  have hm_le_bm : m ≤ 2 * k ^ 2 - m := Nat.le_trans hm_le_B hB_le_bm
  have hbm_sub : (2 * k ^ 2 - m) - m = 2 * k ^ 2 - 2 * m := by
    rw [Nat.sub_sub, ← Nat.two_mul]
  have hm1m_eq : (m + 1) * m = m * (m - 1) + 2 * m := by
    cases m with
    | zero => simp
    | succ r => rw [Nat.add_sub_cancel]; ring
  have hm1m_le_2B : (m + 1) * m ≤ 2 * B := by
    have h1 : (m + 1) * m ≤ k * k := Nat.mul_le_mul hm hm_le_k
    have h2B_eq : 2 * B = 4 * k ^ 2 - 2 * k := by
      dsimp only [B]
      rw [Nat.mul_sub_left_distrib, ← Nat.mul_assoc]
    have h4 : k ^ 2 + 2 * k ≤ 4 * k ^ 2 := by
      have h2k_le_3sq : 2 * k ≤ 3 * k ^ 2 :=
        Nat.le_trans h2k_le_2sq (Nat.mul_le_mul_right (k ^ 2) (Nat.le_succ 2))
      calc
        k ^ 2 + 2 * k ≤ k ^ 2 + 3 * k ^ 2 := Nat.add_le_add_left h2k_le_3sq _
        _ = 4 * k ^ 2 := by ring
    exact Nat.le_trans (h1.trans_eq (sq k).symm) (by rw [h2B_eq]; exact Nat.le_sub_of_add_le h4)
  let A := 2 * B - m * (m - 1)
  have hA_le : A ≤ 2 * B := Nat.sub_le (2 * B) _
  have h2m_le_A : 2 * m ≤ A := by
    have h1 : 2 * m + m * (m - 1) ≤ 2 * B := by rw [Nat.add_comm, ← hm1m_eq]; exact hm1m_le_2B
    exact Nat.le_sub_of_add_le h1
  have hA_sub : A - 2 * m = 2 * B - (m + 1) * m := by
    dsimp only [A]
    rw [Nat.sub_sub, hm1m_eq]
  have hineq1 : (A - 2 * m) * B ≤ A * (B - m) := by
    have hAm_le : A * m ≤ 2 * m * B := by
      calc
        A * m ≤ (2 * B) * m := Nat.mul_le_mul_right m hA_le
        _ = 2 * m * B := by rw [Nat.mul_assoc, Nat.mul_comm B m, ← Nat.mul_assoc]
    have hsum : (A - 2 * m) * B + A * m ≤ A * (B - m) + A * m := by
      calc
        (A - 2 * m) * B + A * m ≤ (A - 2 * m) * B + 2 * m * B := Nat.add_le_add_left hAm_le _
        _ = ((A - 2 * m) + 2 * m) * B := (Nat.add_mul _ _ _).symm
        _ = A * B := by rw [Nat.sub_add_cancel h2m_le_A]
        _ = A * ((B - m) + m) := by rw [Nat.sub_add_cancel hm_le_B]
        _ = A * (B - m) + A * m := Nat.mul_add _ _ _
    exact Nat.le_of_add_le_add_right hsum
  have hineq2 : (B - m) * (2 * k ^ 2 - m) ≤ B * (2 * k ^ 2 - 2 * m) := by
    let b := 2 * k ^ 2 - m
    have hBm_le : B * m ≤ m * b := by
      rw [Nat.mul_comm B m]
      exact Nat.mul_le_mul_left m hB_le_bm
    have hsum : (B - m) * b + B * m ≤ B * (b - m) + B * m := by
      calc
        (B - m) * b + B * m ≤ (B - m) * b + m * b := Nat.add_le_add_left hBm_le _
        _ = ((B - m) + m) * b := (Nat.add_mul _ _ _).symm
        _ = B * b := by rw [Nat.sub_add_cancel hm_le_B]
        _ = B * ((b - m) + m) := by rw [Nat.sub_add_cancel hm_le_bm]
        _ = B * (b - m) + B * m := Nat.mul_add _ _ _
    have h2' := Nat.le_of_add_le_add_right hsum
    simpa only [b, hbm_sub] using h2'
  rw [← hA_sub]
  calc
    (A - 2 * m) * (2 * k ^ 2 - m) * B
        = ((A - 2 * m) * B) * (2 * k ^ 2 - m) := by rw [Nat.mul_right_comm]
    _ ≤ (A * (B - m)) * (2 * k ^ 2 - m) := Nat.mul_le_mul_right _ hineq1
    _ = A * ((B - m) * (2 * k ^ 2 - m)) := Nat.mul_assoc _ _ _
    _ ≤ A * (B * (2 * k ^ 2 - 2 * m)) := Nat.mul_le_mul_left A hineq2
    _ = A * (2 * k ^ 2 - 2 * m) * B := by
          rw [Nat.mul_comm B (2 * k ^ 2 - 2 * m), ← Nat.mul_assoc]

private lemma prod_weierstrass {k : ℕ} (hk : 1 ≤ k) :
    ∀ m : ℕ, m ≤ k →
      (2 * (2 * k ^ 2 - k) - m * (m - 1)) * ∏ j ∈ Finset.range m, (2 * k ^ 2 - j) ≤
        2 * (2 * k ^ 2 - k) * ∏ j ∈ Finset.range m, (2 * k ^ 2 - 2 * j)
  | 0, _ => by simp
  | m + 1, hm => by
    let B := 2 * k ^ 2 - k
    have hB_pos : 0 < B := by
      have hk_le_sq : k ≤ k ^ 2 := by
        calc
          k = k * 1 := (Nat.mul_one k).symm
          _ ≤ k * k := Nat.mul_le_mul_left k hk
          _ = k ^ 2 := (sq k).symm
      have hlt : k < 2 * k ^ 2 := by
        calc
          k < k + k := Nat.lt_add_of_pos_right hk
          _ = 2 * k := (Nat.two_mul k).symm
          _ ≤ 2 * k ^ 2 := Nat.mul_le_mul_left 2 hk_le_sq
      exact Nat.sub_pos_of_lt hlt
    have ih := prod_weierstrass hk m (Nat.le_of_succ_le hm)
    have hstep := prod_weierstrass_step hk hm
    rw [Finset.prod_range_succ, Finset.prod_range_succ]
    apply Nat.le_of_mul_le_mul_right _ hB_pos
    calc
      (2 * B - (m + 1) * m) * ((∏ j ∈ Finset.range m, (2 * k ^ 2 - j)) * (2 * k ^ 2 - m)) * B
          = ((2 * B - (m + 1) * m) * (2 * k ^ 2 - m) * B) *
            ∏ j ∈ Finset.range m, (2 * k ^ 2 - j) := by
              rw [Nat.mul_comm (∏ j ∈ Finset.range m, (2 * k ^ 2 - j)) (2 * k ^ 2 - m),
                ← Nat.mul_assoc, Nat.mul_right_comm]
      _ ≤ ((2 * B - m * (m - 1)) * (2 * k ^ 2 - 2 * m) * B) *
            ∏ j ∈ Finset.range m, (2 * k ^ 2 - j) := Nat.mul_le_mul_right _ hstep
      _ = ((2 * B - m * (m - 1)) * ∏ j ∈ Finset.range m, (2 * k ^ 2 - j)) *
            ((2 * k ^ 2 - 2 * m) * B) := by
              rw [Nat.mul_assoc (2 * B - m * (m - 1)), Nat.mul_right_comm]
      _ ≤ (2 * B * ∏ j ∈ Finset.range m, (2 * k ^ 2 - 2 * j)) * ((2 * k ^ 2 - 2 * m) * B) :=
            Nat.mul_le_mul_right _ ih
      _ = 2 * B * ((∏ j ∈ Finset.range m, (2 * k ^ 2 - 2 * j)) * (2 * k ^ 2 - 2 * m)) * B := by
            rw [Nat.mul_assoc, ← Nat.mul_assoc (∏ j ∈ Finset.range m, (2 * k ^ 2 - 2 * j)),
              ← Nat.mul_assoc]

private lemma descFactorial_eq_prod_range_nat (n : ℕ) :
    ∀ m : ℕ, n.descFactorial m = ∏ j ∈ Finset.range m, (n - j)
  | 0 => by simp
  | m + 1 => by
    rw [Nat.descFactorial_succ, Finset.prod_range_succ, descFactorial_eq_prod_range_nat n m,
      Nat.mul_comm]

private lemma three_mul_choose_le {k : ℕ} (hk : 1 ≤ k) :
    3 * (2 * k ^ 2).choose k ≤ 2 ^ (k + 2) * (k ^ 2).choose k := by
  let B := 2 * k ^ 2 - k
  have hk_le_sq : k ≤ k ^ 2 := by
    calc
      k = k * 1 := (Nat.mul_one k).symm
      _ ≤ k * k := Nat.mul_le_mul_left k hk
      _ = k ^ 2 := (sq k).symm
  have hB_pos : 0 < B := by
    have hlt : k < 2 * k ^ 2 := by
      calc
        k < k + k := Nat.lt_add_of_pos_right hk
        _ = 2 * k := (Nat.two_mul k).symm
        _ ≤ 2 * k ^ 2 := Nat.mul_le_mul_left 2 hk_le_sq
    exact Nat.sub_pos_of_lt hlt
  have h2B_pos : 0 < 2 * B := Nat.mul_pos (Nat.zero_lt_succ 1) hB_pos
  have hprod := prod_weierstrass hk k le_rfl
  have hdesc1 : ∏ j ∈ Finset.range k, (2 * k ^ 2 - j) = k.factorial * (2 * k ^ 2).choose k := by
    rw [← descFactorial_eq_prod_range_nat, Nat.descFactorial_eq_factorial_mul_choose]
  have hdesc2 : ∏ j ∈ Finset.range k, (2 * k ^ 2 - 2 * j) =
      2 ^ k * (k.factorial * (k ^ 2).choose k) := by
    calc
      ∏ j ∈ Finset.range k, (2 * k ^ 2 - 2 * j)
          = ∏ j ∈ Finset.range k, (2 * (k ^ 2 - j)) := by
              refine Finset.prod_congr rfl fun j _ => (Nat.mul_sub_left_distrib 2 (k ^ 2) j).symm
      _ = (∏ _j ∈ Finset.range k, 2) * ∏ j ∈ Finset.range k, (k ^ 2 - j) :=
            Finset.prod_mul_distrib
      _ = 2 ^ k * (k ^ 2).descFactorial k := by
            rw [Finset.prod_const, Finset.card_range, ← descFactorial_eq_prod_range_nat]
      _ = 2 ^ k * (k.factorial * (k ^ 2).choose k) := by
            rw [Nat.descFactorial_eq_factorial_mul_choose]
  have hcoeff : 3 * (2 * B) ≤ 4 * (2 * B - k * (k - 1)) := by
    have h4k_le : 4 * (k * (k - 1)) ≤ 2 * B := by
      have h2B_eq : 2 * B = 4 * k ^ 2 - 2 * k := by
        dsimp only [B]
        rw [Nat.mul_sub_left_distrib, ← Nat.mul_assoc]
      rw [h2B_eq]
      have hsum : 4 * (k * (k - 1)) + 2 * k ≤ 4 * k ^ 2 := by
        have h4k_sub : 4 * (k * (k - 1)) + 4 * k = 4 * k ^ 2 := by
          calc
            4 * (k * (k - 1)) + 4 * k = 4 * k * ((k - 1) + 1) := by ring
            _ = 4 * k * k := by rw [Nat.sub_add_cancel hk]
            _ = 4 * k ^ 2 := by ring
        have h24 : 2 * k ≤ 4 * k := Nat.mul_le_mul_right k (Nat.le_add_left 2 2)
        exact Nat.le_trans (Nat.add_le_add_left h24 _) h4k_sub.le
      exact Nat.le_sub_of_add_le hsum
    have hkk_le : k * (k - 1) ≤ 2 * B :=
      Nat.le_trans (Nat.le_mul_of_pos_left _ (Nat.zero_lt_succ 3)) h4k_le
    have hadd : 3 * (2 * B) + 4 * (k * (k - 1)) ≤ 4 * (2 * B - k * (k - 1)) + 4 * (k * (k - 1)) := by
      calc
        3 * (2 * B) + 4 * (k * (k - 1))
            ≤ 3 * (2 * B) + 2 * B := Nat.add_le_add_left h4k_le _
        _ = 4 * (2 * B) := by ring
        _ = 4 * ((2 * B - k * (k - 1)) + k * (k - 1)) := by rw [Nat.sub_add_cancel hkk_le]
        _ = 4 * (2 * B - k * (k - 1)) + 4 * (k * (k - 1)) := by ring
    exact Nat.le_of_add_le_add_right hadd
  have hmain : (2 * B) * (k.factorial * (3 * (2 * k ^ 2).choose k)) ≤
      (2 * B) * (k.factorial * (2 ^ (k + 2) * (k ^ 2).choose k)) := by
    rw [hdesc1, hdesc2] at hprod
    have hpow2 : 4 * 2 ^ k = 2 ^ (k + 2) := by ring
    calc
      (2 * B) * (k.factorial * (3 * (2 * k ^ 2).choose k))
          = (3 * (2 * B)) * (k.factorial * (2 * k ^ 2).choose k) := by ring
      _ ≤ (4 * (2 * B - k * (k - 1))) * (k.factorial * (2 * k ^ 2).choose k) :=
            Nat.mul_le_mul_right _ hcoeff
      _ = 4 * ((2 * B - k * (k - 1)) * (k.factorial * (2 * k ^ 2).choose k)) := by ring
      _ ≤ 4 * (2 * B * (2 ^ k * (k.factorial * (k ^ 2).choose k))) :=
            Nat.mul_le_mul_left 4 hprod
      _ = (2 * B) * (k.factorial * ((4 * 2 ^ k) * (k ^ 2).choose k)) := by ring
      _ = (2 * B) * (k.factorial * (2 ^ (k + 2) * (k ^ 2).choose k)) := by rw [hpow2]
  exact Nat.le_of_mul_le_mul_left
    (Nat.le_of_mul_le_mul_left hmain h2B_pos) (Nat.factorial_pos k)

private lemma bernoulli_nat (a b : ℕ) :
    ∀ m : ℕ, a ^ (m + 1) + m * b * a ^ m ≤ a * (a + b) ^ m
  | 0 => by simp
  | m + 1 => by
    have ih := bernoulli_nat a b m
    calc
      a ^ (m + 2) + (m + 1) * b * a ^ (m + 1)
          = a ^ (m + 1) * a + m * b * a ^ m * a + b * a ^ (m + 1) := by ring
      _ ≤ a ^ (m + 1) * a + m * b * a ^ m * a + (b * a ^ (m + 1) + m * b * a ^ m * b) :=
            Nat.add_le_add_left (Nat.le_add_right _ _) _
      _ = (a ^ (m + 1) + m * b * a ^ m) * (a + b) := by ring
      _ ≤ (a * (a + b) ^ m) * (a + b) := Nat.mul_le_mul_right (a + b) ih
      _ = a * (a + b) ^ (m + 1) := by ring

private lemma five_mul_pow_le_two_mul_pow {s Q r : ℕ} (hs : 2 ≤ s) (hr : r ≤ Q)
    (h3Q : 3 * Q ≤ 2 * s * r) : 5 * (Q - r) ^ s ≤ 2 * Q ^ s := by
  have hs_pos : 0 < s := Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hs
  have h2s_pos : 0 < 2 * s := Nat.mul_pos (Nat.zero_lt_succ 1) hs_pos
  have h3_le_2s : 3 ≤ 2 * s := by
    calc
      3 ≤ 4 := Nat.le_succ 3
      _ = 2 * 2 := rfl
      _ ≤ 2 * s := Nat.mul_le_mul_left 2 hs
  have hbern : 5 * (2 * s) ^ s ≤ 2 * (2 * s + 3) ^ s := by
    have hb := bernoulli_nat (2 * s) 3 s
    have hlhs : 5 * s * (2 * s) ^ s = (2 * s) ^ (s + 1) + s * 3 * (2 * s) ^ s := by
      calc
        5 * s * (2 * s) ^ s = (2 * s + 3 * s) * (2 * s) ^ s := by
              rw [← Nat.add_mul 2 3 s]
        _ = (2 * s) * (2 * s) ^ s + 3 * s * (2 * s) ^ s := Nat.add_mul _ _ _
        _ = (2 * s) ^ (s + 1) + s * 3 * (2 * s) ^ s := by
              rw [Nat.pow_succ', Nat.mul_comm 3 s]
    rw [← hlhs] at hb
    have hmul : s * (5 * (2 * s) ^ s) ≤ s * (2 * (2 * s + 3) ^ s) := by
      calc
        s * (5 * (2 * s) ^ s) = 5 * s * (2 * s) ^ s := by rw [Nat.mul_left_comm, ← Nat.mul_assoc]
        _ ≤ 2 * s * (2 * s + 3) ^ s := hb
        _ = s * (2 * (2 * s + 3) ^ s) := by rw [Nat.mul_comm 2 s, Nat.mul_assoc]
    exact Nat.le_of_mul_le_mul_left hmul hs_pos
  have hdiff_sq : (2 * s - 3) * (2 * s + 3) ≤ (2 * s) * (2 * s) := by
    let t := 2 * s - 3
    have ht : t + 3 = 2 * s := Nat.sub_add_cancel h3_le_2s
    have ht6 : t + 6 = 2 * s + 3 := by rw [← ht, Nat.add_assoc]
    rw [← ht6, ← ht]
    calc
      t * (t + 6) = t * t + t * 6 := Nat.mul_add t t 6
      _ = t * t + (t * 3 + 3 * t) := by
            rw [Nat.mul_comm 3 t, ← Nat.mul_add t 3 3]
      _ ≤ t * t + (t * 3 + 3 * t) + 3 * 3 := Nat.le_add_right _ _
      _ = (t + 3) * (t + 3) := by
            rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, ← Nat.add_assoc, ← Nat.add_assoc]
  have h5_2s : 5 * (2 * s - 3) ^ s ≤ 2 * (2 * s) ^ s := by
    have hpos3 : 0 < (2 * s + 3) ^ s := Nat.pow_pos (Nat.add_pos_left h2s_pos 3)
    have hmul : (2 * s + 3) ^ s * (5 * (2 * s - 3) ^ s) ≤
        (2 * s + 3) ^ s * (2 * (2 * s) ^ s) := by
      calc
        (2 * s + 3) ^ s * (5 * (2 * s - 3) ^ s)
            = 5 * ((2 * s - 3) ^ s * (2 * s + 3) ^ s) := by
                rw [Nat.mul_left_comm, Nat.mul_comm ((2 * s + 3) ^ s)]
        _ = 5 * ((2 * s - 3) * (2 * s + 3)) ^ s := by rw [← Nat.mul_pow]
        _ ≤ 5 * ((2 * s) * (2 * s)) ^ s := Nat.mul_le_mul_left 5 (Nat.pow_le_pow_left hdiff_sq s)
        _ = (5 * (2 * s) ^ s) * (2 * s) ^ s := by rw [Nat.mul_pow, ← Nat.mul_assoc]
        _ ≤ (2 * (2 * s + 3) ^ s) * (2 * s) ^ s := Nat.mul_le_mul_right _ hbern
        _ = (2 * s + 3) ^ s * (2 * (2 * s) ^ s) := by
              rw [Nat.mul_assoc 2, Nat.mul_left_comm 2]
    exact Nat.le_of_mul_le_mul_left hmul hpos3
  have hQr : 2 * s * (Q - r) ≤ (2 * s - 3) * Q := by
    have hsum : 2 * s * (Q - r) + 2 * s * r ≤ (2 * s - 3) * Q + 2 * s * r := by
      calc
        2 * s * (Q - r) + 2 * s * r = 2 * s * ((Q - r) + r) := (Nat.mul_add _ _ _).symm
        _ = 2 * s * Q := by rw [Nat.sub_add_cancel hr]
        _ = ((2 * s - 3) + 3) * Q := by rw [Nat.sub_add_cancel h3_le_2s]
        _ = (2 * s - 3) * Q + 3 * Q := Nat.add_mul _ _ _
        _ ≤ (2 * s - 3) * Q + 2 * s * r := Nat.add_le_add_left h3Q _
    exact Nat.le_of_add_le_add_right hsum
  have h2s_pow_pos : 0 < (2 * s) ^ s := Nat.pow_pos h2s_pos
  have hfinal : (2 * s) ^ s * (5 * (Q - r) ^ s) ≤ (2 * s) ^ s * (2 * Q ^ s) := by
    calc
      (2 * s) ^ s * (5 * (Q - r) ^ s)
          = 5 * ((2 * s) ^ s * (Q - r) ^ s) := Nat.mul_left_comm _ 5 _
      _ = 5 * (2 * s * (Q - r)) ^ s := by rw [← Nat.mul_pow]
      _ ≤ 5 * ((2 * s - 3) * Q) ^ s := Nat.mul_le_mul_left 5 (Nat.pow_le_pow_left hQr s)
      _ = (5 * (2 * s - 3) ^ s) * Q ^ s := by rw [Nat.mul_pow, ← Nat.mul_assoc]
      _ ≤ (2 * (2 * s) ^ s) * Q ^ s := Nat.mul_le_mul_right _ h5_2s
      _ = (2 * s) ^ s * (2 * Q ^ s) := by rw [Nat.mul_assoc 2, Nat.mul_left_comm 2]
  exact Nat.le_of_mul_le_mul_left hfinal h2s_pow_pos

private lemma upper_counting_ineq {N b s Q r : ℕ} (hs : 2 ≤ s) (hb : 1 ≤ b)
    (hNb : N ≤ 5 * b) (hQ : 0 < Q) (hr : r ≤ Q) (h3Q : 3 * Q ≤ 2 * s * r) :
    2 ^ N * (Q - r) ^ (4 * b * s) < Q ^ (4 * b * s) := by
  have hstep : 5 * (Q - r) ^ s ≤ 2 * Q ^ s := five_mul_pow_le_two_mul_pow hs hr h3Q
  have hpow4b : 5 ^ (4 * b) * (Q - r) ^ (4 * b * s) ≤ 2 ^ (4 * b) * Q ^ (4 * b * s) := by
    have h1 : (5 * (Q - r) ^ s) ^ (4 * b) ≤ (2 * Q ^ s) ^ (4 * b) :=
      Nat.pow_le_pow_left hstep (4 * b)
    rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul,
      Nat.mul_comm s (4 * b)] at h1
    exact h1
  have h512_lt_625 : (2 ^ 9) ^ b < (5 ^ 4) ^ b := by
    have hlt : 2 ^ 9 < 5 ^ 4 := by
      show 512 < 625
      exact Nat.lt_of_sub_ne_zero (by intro h; cases h)
    exact Nat.pow_lt_pow_left hlt (Nat.ne_of_gt hb)
  have h5_pos : 0 < 5 ^ (4 * b) := Nat.pow_pos (Nat.zero_lt_succ 4)
  have hQ_pos : 0 < Q ^ (4 * b * s) := Nat.pow_pos hQ
  have hmul : 5 ^ (4 * b) * (2 ^ N * (Q - r) ^ (4 * b * s)) <
      5 ^ (4 * b) * Q ^ (4 * b * s) := by
    calc
      5 ^ (4 * b) * (2 ^ N * (Q - r) ^ (4 * b * s))
          ≤ 5 ^ (4 * b) * (2 ^ (5 * b) * (Q - r) ^ (4 * b * s)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
              (Nat.pow_le_pow_right (Nat.zero_lt_succ 1) hNb))
      _ = 2 ^ (5 * b) * (5 ^ (4 * b) * (Q - r) ^ (4 * b * s)) := Nat.mul_left_comm _ _ _
      _ ≤ 2 ^ (5 * b) * (2 ^ (4 * b) * Q ^ (4 * b * s)) := Nat.mul_le_mul_left _ hpow4b
      _ = (2 ^ (5 * b) * 2 ^ (4 * b)) * Q ^ (4 * b * s) := (Nat.mul_assoc _ _ _).symm
      _ = (2 ^ 9) ^ b * Q ^ (4 * b * s) := by
            rw [← Nat.pow_add, ← Nat.add_mul 5 4 b, Nat.pow_mul]
      _ < (5 ^ 4) ^ b * Q ^ (4 * b * s) := Nat.mul_lt_mul_of_pos_right h512_lt_625 hQ_pos
      _ = 5 ^ (4 * b) * Q ^ (4 * b * s) := by rw [← Nat.pow_mul]
  exact Nat.lt_of_mul_lt_mul_left hmul

private lemma four_mul_block_lt {k : ℕ} (hk : 3 ≤ k) :
    4 * ((2 * k ^ 2) / 5 + 1) < 2 * k ^ 2 := by
  by_cases hk3 : k = 3
  · rw [hk3]
    show 4 * (18 / 5 + 1) < 18
    exact Nat.lt_of_sub_ne_zero (by intro h; cases h)
  · have hk4 : 4 ≤ k := Nat.lt_of_le_of_ne hk (Ne.symm hk3)
    have hN32 : 32 ≤ 2 * k ^ 2 := by
      calc
        32 = 2 * (4 * 4) := rfl
        _ ≤ 2 * (k * k) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul hk4 hk4)
        _ = 2 * k ^ 2 := by rw [sq]
    have hq6 : 6 ≤ (2 * k ^ 2) / 5 := by
      have h1 : 5 * 6 ≤ 2 * k ^ 2 := Nat.le_trans (Nat.le_add_right 30 2) hN32
      exact (Nat.le_div_iff_mul_le (Nat.zero_lt_succ 4)).mpr (by rw [Nat.mul_comm]; exact h1)
    have h5q_le : 5 * ((2 * k ^ 2) / 5) ≤ 2 * k ^ 2 := Nat.mul_div_le (2 * k ^ 2) 5
    calc
      4 * ((2 * k ^ 2) / 5 + 1) = 4 * ((2 * k ^ 2) / 5) + 4 := Nat.mul_add 4 _ 1
      _ < 4 * ((2 * k ^ 2) / 5) + (2 * k ^ 2) / 5 :=
            Nat.add_lt_add_left (Nat.lt_of_lt_of_le (Nat.lt_succ_self 4)
              (Nat.le_trans (Nat.le_succ 5) hq6)) _
      _ = 4 * ((2 * k ^ 2) / 5) + 1 * ((2 * k ^ 2) / 5) := by rw [Nat.one_mul]
      _ = 5 * ((2 * k ^ 2) / 5) := (Nat.add_mul 4 1 _).symm
      _ ≤ 2 * k ^ 2 := h5q_le

private lemma minChromaticEdges_lt_upper {k : ℕ} (hk : 3 ≤ k) :
    (Hypergraph.minChromaticEdges k 3).toNat < k ^ 2 * 2 ^ (k + 1) := by
  have hk1 : 1 ≤ k := Nat.le_trans (Nat.le_succ 1) (Nat.le_trans (Nat.le_succ 2) hk)
  have hk2 : 2 ≤ k := Nat.le_trans (Nat.le_succ 2) hk
  let N := 2 * k ^ 2
  let b := N / 5 + 1
  let s := 2 ^ k
  let M := 4 * b * s
  let E : Finset (Finset (Fin N)) := (Finset.univ : Finset (Fin N)).powersetCard k
  let Q := E.card
  have hQ_eq : Q = N.choose k := by
    dsimp only [Q, E]
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hk_le_N : k ≤ N := by
    have hk_le_sq : k ≤ k ^ 2 := by
      calc
        k = k * 1 := (Nat.mul_one k).symm
        _ ≤ k * k := Nat.mul_le_mul_left k hk1
        _ = k ^ 2 := (sq k).symm
    exact Nat.le_trans hk_le_sq (by dsimp only [N]; rw [Nat.two_mul]; exact Nat.le_add_right _ _)
  have hQ_pos : 0 < Q := by
    rw [hQ_eq]
    exact Nat.choose_pos hk_le_N
  let r₀ := 2 * (k ^ 2).choose k
  have hr₀_le_Q : r₀ ≤ Q := by
    rw [hQ_eq]
    have h := two_mul_choose_le_add_choose k (k ^ 2) 0 (Nat.zero_le _)
    have h0 : (0 : ℕ).choose k = 0 := Nat.choose_eq_zero_of_lt hk1
    rw [h0, Nat.zero_add, Nat.sub_zero] at h
    exact h
  have h3Q : 3 * Q ≤ 2 * s * r₀ := by
    rw [hQ_eq]
    have h := three_mul_choose_le hk1
    have hrhs : 2 ^ (k + 2) * (k ^ 2).choose k = 2 * s * r₀ := by
      dsimp only [s, r₀]; ring
    rw [← hrhs]
    exact h
  have hs2 : 2 ≤ s := by
    dsimp only [s]
    calc
      2 = 2 ^ 1 := (Nat.pow_one 2).symm
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (Nat.zero_lt_succ 1) hk1
  have hNb : N ≤ 5 * b := by
    dsimp only [b]
    have hdiv := Nat.div_add_mod N 5
    have hmod : N % 5 ≤ 5 := Nat.le_of_lt (Nat.mod_lt N (Nat.zero_lt_succ 4))
    calc
      N = 5 * (N / 5) + N % 5 := hdiv.symm
      _ ≤ 5 * (N / 5) + 5 := Nat.add_le_add_left hmod _
      _ = 5 * (N / 5 + 1) := (Nat.mul_add 5 (N / 5) 1).symm
  have hcount : 2 ^ N * (Q - r₀) ^ M < Q ^ M :=
    upper_counting_ineq hs2 (Nat.succ_le_succ (Nat.zero_le _)) hNb hQ_pos hr₀_le_Q h3Q
  let isMono : (Fin N → Fin 2) → Finset (Fin N) → Prop := fun c e =>
    (∀ v ∈ e, c v = 0) ∨ (∀ v ∈ e, c v = 1)
  let : DecidableRel isMono := fun c e =>
    inferInstanceAs (Decidable ((∀ v ∈ e, c v = 0) ∨ (∀ v ∈ e, c v = 1)))
  let BadTuples : (Fin N → Fin 2) → Finset (Fin M → {e // e ∈ E}) := fun c =>
    Finset.univ.filter (fun f => ∀ i : Fin M, ¬ isMono c (f i).1)
  have hBad_card_le : ∀ c : Fin N → Fin 2, (BadTuples c).card ≤ (Q - r₀) ^ M := by
    intro c
    let NonMono : Finset {e // e ∈ E} := Finset.univ.filter (fun e => ¬ isMono c e.1)
    let Mono : Finset {e // e ∈ E} := Finset.univ.filter (fun e => isMono c e.1)
    have hNM_sum : NonMono.card + Mono.card = Q := by
      have hdisj : Disjoint NonMono Mono := by
        rw [Finset.disjoint_left]
        intro e he1 he2
        exact (Finset.mem_filter.mp he1).2 (Finset.mem_filter.mp he2).2
      have hunion : NonMono ∪ Mono = Finset.univ := by
        ext e
        simp only [NonMono, Mono, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          iff_true]
        exact em (isMono c e.1) |>.symm
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_coe]
    have hMono_ge : r₀ ≤ Mono.card := by
      let A₀ : Finset (Fin N) := Finset.univ.filter (fun v => c v = 0)
      let A₁ : Finset (Fin N) := Finset.univ.filter (fun v => c v = 1)
      have hA_disj : Disjoint A₀ A₁ := by
        rw [Finset.disjoint_left]
        intro v hv0 hv1
        rw [Finset.mem_filter] at hv0 hv1
        cases congrArg Fin.val (hv0.2.symm.trans hv1.2)
      have hA_union : A₀ ∪ A₁ = Finset.univ := by
        ext v
        simp only [A₀, A₁, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact fin2_cases_eq (c v)
      have hA_sum : A₀.card + A₁.card = N := by
        rw [← Finset.card_union_of_disjoint hA_disj, hA_union, Finset.card_univ, Fintype.card_fin]
      have hA1_eq : A₁.card = 2 * k ^ 2 - A₀.card := Nat.eq_sub_of_add_eq' hA_sum
      let P₀ := A₀.powersetCard k
      let P₁ := A₁.powersetCard k
      have hP_disj : Disjoint P₀ P₁ := by
        rw [Finset.disjoint_left]
        intro e he0 he1
        rw [Finset.mem_powersetCard] at he0 he1
        have hene : e.Nonempty := Finset.card_pos.mp (by rw [he0.2]; exact hk1)
        rcases hene with ⟨v, hv⟩
        exact Finset.disjoint_left.mp hA_disj (he0.1 hv) (he1.1 hv)
      have hP_sub : (P₀ ∪ P₁) ⊆ Mono.image Subtype.val := by
        intro e he
        rw [Finset.mem_union] at he
        rcases he with he0 | he1
        · rw [Finset.mem_powersetCard] at he0
          have heE : e ∈ E := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ e, he0.2⟩
          refine Finset.mem_image.mpr ⟨⟨e, heE⟩, ?_, rfl⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl fun v hv => (Finset.mem_filter.mp (he0.1 hv)).2⟩
        · rw [Finset.mem_powersetCard] at he1
          have heE : e ∈ E := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ e, he1.2⟩
          refine Finset.mem_image.mpr ⟨⟨e, heE⟩, ?_, rfl⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr fun v hv => (Finset.mem_filter.mp (he1.1 hv)).2⟩
      calc
        r₀ ≤ A₀.card.choose k + (2 * k ^ 2 - A₀.card).choose k :=
              two_mul_choose_le_add_choose k (k ^ 2) A₀.card
                (Nat.le_trans (Nat.le_add_right A₀.card A₁.card) hA_sum.le)
        _ = A₀.card.choose k + A₁.card.choose k := by rw [hA1_eq]
        _ = P₀.card + P₁.card := by rw [Finset.card_powersetCard, Finset.card_powersetCard]
        _ = (P₀ ∪ P₁).card := (Finset.card_union_of_disjoint hP_disj).symm
        _ ≤ (Mono.image Subtype.val).card := Finset.card_le_card hP_sub
        _ = Mono.card := Finset.card_image_of_injective _ Subtype.val_injective
    have hNM_le : NonMono.card ≤ Q - r₀ := by
      have h1 : NonMono.card = Q - Mono.card := by rw [← hNM_sum, Nat.add_sub_cancel]
      rw [h1]
      exact Nat.sub_le_sub_left hMono_ge Q
    let liftFun : (Fin M → {e // e ∈ NonMono}) → (Fin M → {e // e ∈ E}) := fun g i => (g i).1
    have hlift_inj : Function.Injective liftFun := by
      intro g₁ g₂ hEq
      funext i
      exact Subtype.ext (congrFun hEq i)
    have hBad_eq : BadTuples c = Finset.univ.image liftFun := by
      ext f
      simp only [BadTuples, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hf
        refine ⟨fun i => ⟨f i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf i⟩⟩, rfl⟩
      · rintro ⟨g, rfl⟩ i
        exact (Finset.mem_filter.mp (g i).2).2
    rw [hBad_eq, Finset.card_image_of_injective _ hlift_inj, Finset.card_univ, Fintype.card_fun,
      Fintype.card_coe, Fintype.card_fin]
    exact Nat.pow_le_pow_left hNM_le M
  have hbiUnion_lt :
      (Finset.univ.biUnion BadTuples).card <
        (Finset.univ : Finset (Fin M → {e // e ∈ E})).card := by
    calc
      (Finset.univ.biUnion BadTuples).card
          ≤ ∑ c : Fin N → Fin 2, (BadTuples c).card := Finset.card_biUnion_le
      _ ≤ ∑ _c : Fin N → Fin 2, (Q - r₀) ^ M := Finset.sum_le_sum fun c _ => hBad_card_le c
      _ = 2 ^ N * (Q - r₀) ^ M := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
              Fintype.card_fin, smul_eq_mul]
      _ < Q ^ M := hcount
      _ = (Finset.univ : Finset (Fin M → {e // e ∈ E})).card := by
            rw [Finset.card_univ, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin]
  have hgood_ne :
      ((Finset.univ : Finset (Fin M → {e // e ∈ E})) \ Finset.univ.biUnion BadTuples).Nonempty := by
    rw [Finset.sdiff_nonempty]
    intro hsub
    exact Nat.not_lt_of_ge (Finset.card_le_card hsub) hbiUnion_lt
  rcases hgood_ne with ⟨f, hf⟩
  rw [Finset.mem_sdiff] at hf
  let H : Finset (Finset (Fin N)) := Finset.univ.image (fun i : Fin M => (f i).1)
  have huH : H.IsUniform k := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨i, -, rfl⟩
    exact (Finset.mem_powersetCard.mp (f i).2).2
  have hncH : ¬ H.HypergraphColorable 2 := by
    rintro ⟨c, hc⟩
    have hf_not : f ∉ BadTuples c := fun hmem =>
      hf.2 (Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ c, hmem⟩)
    simp only [BadTuples, Finset.mem_filter, Finset.mem_univ, true_and, not_forall, not_not] at hf_not
    rcases hf_not with ⟨i, hi⟩
    have hmemH : (f i).1 ∈ H := Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
    rcases hc (f i).1 hmemH with ⟨x, hx, y, hy, hxy⟩
    rcases hi with h0 | h1
    · exact hxy ((h0 x hx).trans (h0 y hy).symm)
    · exact hxy ((h1 x hx).trans (h1 y hy).symm)
  have hM_lt : M < k ^ 2 * 2 ^ (k + 1) := by
    dsimp only [M, b, s, N]
    calc
      4 * ((2 * k ^ 2) / 5 + 1) * 2 ^ k < (2 * k ^ 2) * 2 ^ k :=
        Nat.mul_lt_mul_of_pos_right (four_mul_block_lt hk) (Nat.pow_pos (Nat.zero_lt_succ 1))
      _ = k ^ 2 * (2 * 2 ^ k) := by rw [Nat.mul_comm 2 (k ^ 2), Nat.mul_assoc]
      _ = k ^ 2 * 2 ^ (k + 1) := by ring
  calc
    (Hypergraph.minChromaticEdges k 3).toNat ≤ H.card :=
      minChromaticEdges_three_toNat_le hk2 H huH hncH
    _ ≤ (Finset.univ : Finset (Fin M)).card := Finset.card_image_le
    _ = M := by simp
    _ < k ^ 2 * 2 ^ (k + 1) := hM_lt

/-! ### Peg Board Point #36: `Erdos629.erdos_629.variants.ert_bounds` -/

/--
Erdős, Rubin, and Taylor [ERT80]: for every `k ≥ 1`,
`2 ^ (k - 1) < n k ∧ n k < k ^ 2 * 2 ^ (k + 2)`.
-/
theorem erdos_629.variants.ert_bounds (k : ℕ) (hk : 1 ≤ k) :
    2 ^ (k - 1) < n k ∧ n k < k ^ 2 * 2 ^ (k + 2) := by
  by_cases hk1 : k = 1
  · rw [hk1, n_one_eq_two]
    exact ⟨Nat.lt_succ_self 1, Nat.lt_of_sub_ne_zero (by intro h; cases h)⟩
  · by_cases hk2 : k = 2
    · rw [hk2, erdos_629.variants.n_two]
      exact ⟨Nat.lt_of_sub_ne_zero (by intro h; cases h),
        Nat.lt_of_sub_ne_zero (by intro h; cases h)⟩
    · have hk3 : 3 ≤ k := by
        cases k with
        | zero => cases hk
        | succ a =>
          cases a with
          | zero => exact absurd rfl hk1
          | succ b =>
            cases b with
            | zero => exact absurd rfl hk2
            | succ c => exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le c)))
      have hk_ge2 : 2 ≤ k := Nat.le_trans (Nat.le_succ 2) hk3
      rcases erdos_629.variants.property_b k hk_ge2 with ⟨hlow, hup⟩
      refine ⟨Nat.lt_of_lt_of_le (two_pow_lt_minChromaticEdges hk_ge2) hlow, ?_⟩
      calc
        n k ≤ 2 * (Hypergraph.minChromaticEdges k 3).toNat := hup
        _ < 2 * (k ^ 2 * 2 ^ (k + 1)) :=
              Nat.mul_lt_mul_of_pos_left (minChromaticEdges_lt_upper hk3) (Nat.zero_lt_succ 1)
        _ = k ^ 2 * (2 * 2 ^ (k + 1)) := Nat.mul_left_comm 2 (k ^ 2) (2 ^ (k + 1))
        _ = k ^ 2 * 2 ^ (k + 2) := by rw [← Nat.pow_succ']

end Erdos629
