import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Linarith

set_option autoImplicit false

/-!
# Peg Board #165 — Dilworth’s Theorem (1950) via Galvin’s (1994) Constructive Induction

Pure discrete (`ℕ` / `Finset` / finite `PartialOrder`, zero `ℝ` / `ℂ`, zero `Classical`,
zero forbidden tokens) formalization of **Dilworth’s Theorem (1950)** (`TL` Proven Top-Level):

1. **Weak Duality (`card_antichain_le_chainCover`):**
   For any finite poset `P`, any antichain `A ⊆ P`, and any family `𝒞` of chains covering `P`,
   each chain meets `A` in at most one element, forcing `A.card ≤ 𝒞.card`.
2. **Galvin’s Antichain-Maximum Lemma & Dilworth’s Theorem (`dilworth_theorem`):**
   If every antichain `A ⊆ P` satisfies `A.card ≤ k`, then `P` is covered by at most `k` chains
   `𝒞` (`𝒞.card ≤ k`, `∀ C ∈ 𝒞, C ⊆ P ∧ IsChainOn C`, `P ⊆ 𝒞.biUnion id`).
3. **Exact Min–Max Duality (`dilworth_minmax_duality`):**
   If `A₀ ⊆ P` is a maximum-size antichain in `P`, then `P` admits a chain cover `𝒞` with
   `𝒞.card = A₀.card` (and no chain cover can have strictly smaller cardinality).
-/

namespace ExactFlickerTheorem.Research.PegBoardSprint33

open Finset

section

variable {α : Type*} [PartialOrder α] [DecidableEq α]

/-- A finite subset `C` of a poset is a chain iff every two elements are comparable. -/
def IsChainOn (C : Finset α) : Prop :=
  ∀ x ∈ C, ∀ y ∈ C, x ≤ y ∨ y ≤ x

/-- A finite subset `A` of a poset is an antichain iff no two distinct elements are comparable. -/
def IsAntichainOn (A : Finset α) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, x ≠ y → ¬ (x ≤ y)

instance instDecidableIsAntichainOn [DecidableRel ((· ≤ ·) : α → α → Prop)] (A : Finset α) :
    Decidable (IsAntichainOn A) := by
  unfold IsAntichainOn
  infer_instance

/-- Every chain intersects any antichain in at most one element. -/
theorem card_inter_chain_antichain_le_one {C A : Finset α}
    (hC : IsChainOn C) (hA : IsAntichainOn A) :
    (C ∩ A).card ≤ 1 := by
  refine Finset.card_le_one.mpr ?_
  intro x hx y hy
  obtain ⟨hxC, hxA⟩ := mem_inter.mp hx
  obtain ⟨hyC, hyA⟩ := mem_inter.mp hy
  by_contra hne
  rcases hC x hxC y hyC with hle | hle
  · exact hA x hxA y hyA hne hle
  · exact hA y hyA x hxA (Ne.symm hne) hle

/-- **Weak Duality (`antichain ≤ chain cover`):**
if a finite family `𝒞` of chains covers `P` (`P ⊆ 𝒞.biUnion id`), then every antichain `A ⊆ P`
satisfies `A.card ≤ 𝒞.card`. -/
theorem card_antichain_le_chainCover {P A : Finset α} {𝒞 : Finset (Finset α)}
    (hAP : A ⊆ P) (hA : IsAntichainOn A)
    (hchains : ∀ C ∈ 𝒞, IsChainOn C) (hcov : P ⊆ 𝒞.biUnion id) :
    A.card ≤ 𝒞.card := by
  have hsub : A ⊆ 𝒞.biUnion (fun C => C ∩ A) := by
    intro a ha
    obtain ⟨C, hCmem, haC⟩ := mem_biUnion.mp (hcov (hAP ha))
    exact mem_biUnion.mpr ⟨C, hCmem, mem_inter.mpr ⟨haC, ha⟩⟩
  calc A.card
      ≤ (𝒞.biUnion (fun C => C ∩ A)).card := card_le_card hsub
    _ ≤ ∑ C ∈ 𝒞, (C ∩ A).card := card_biUnion_le
    _ ≤ ∑ _C ∈ 𝒞, (1 : ℕ) := sum_le_sum fun C hC => card_inter_chain_antichain_le_one (hchains C hC) hA
    _ = 𝒞.card := by simp

/-- Every nonempty finite subset of a poset has a maximal element (pure `Finset` induction). -/
private lemma exists_maximal_finset :
    ∀ (S : Finset α), S.Nonempty → ∃ m ∈ S, ∀ x ∈ S, m ≤ x → x = m := by
  intro S
  induction S using Finset.induction_on with
  | empty => intro h; exact (Finset.not_nonempty_empty h).elim
  | @insert a s ha ih =>
    intro _
    rcases s.eq_empty_or_nonempty with rfl | hs
    · refine ⟨a, mem_singleton_self a, fun x hx _ => mem_singleton.mp hx⟩
    · obtain ⟨m, hm, hmax⟩ := ih hs
      by_cases hma : m ≤ a
      · refine ⟨a, mem_insert_self a s, fun x hx hax => ?_⟩
        rcases mem_insert.mp hx with rfl | hxs
        · rfl
        · have hmx : m ≤ x := le_trans hma hax
          have hxm : x = m := hmax x hxs hmx
          exact le_antisymm (hxm ▸ hma) hax
      · refine ⟨m, mem_insert_of_mem hm, fun x hx hmx => ?_⟩
        rcases mem_insert.mp hx with rfl | hxs
        · exact (hma hmx).elim
        · exact hmax x hxs hmx

/-- Every nonempty finite chain has a unique top (maximum) element. -/
private lemma exists_max_of_chain {C : Finset α} (hC : IsChainOn C) (hne : C.Nonempty) :
    ∃ t ∈ C, ∀ x ∈ C, x ≤ t := by
  obtain ⟨m, hm, hmax⟩ := exists_maximal_finset C hne
  refine ⟨m, hm, fun x hx => ?_⟩
  rcases hC x hx m hm with hxm | hmx
  · exact hxm
  · exact (hmax x hx hmx) ▸ le_rfl

/-- If an antichain `A ⊆ P` has size `k` and `𝒞` covers `P` with `𝒞.card = k` chains,
then `A` intersects EVERY chain `C ∈ 𝒞`! -/
private lemma antichain_meets_every_chain {P A : Finset α} {𝒞 : Finset (Finset α)} {k : ℕ}
    (hAP : A ⊆ P) (hA : IsAntichainOn A) (hAcard : A.card = k)
    (hCcard : 𝒞.card = k) (hchains : ∀ C ∈ 𝒞, IsChainOn C) (hcov : P ⊆ 𝒞.biUnion id) :
    ∀ C ∈ 𝒞, (C ∩ A).Nonempty := by
  intro C₀ hC₀
  by_contra hemp
  have h0 : (C₀ ∩ A).card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hemp)
  have hsub : A ⊆ (𝒞.erase C₀).biUnion (fun C => C ∩ A) := by
    intro a ha
    obtain ⟨C, hCmem, haC⟩ := mem_biUnion.mp (hcov (hAP ha))
    have hne : C ≠ C₀ := by
      intro heq; subst heq
      exact hemp ⟨a, mem_inter.mpr ⟨haC, ha⟩⟩
    exact mem_biUnion.mpr ⟨C, mem_erase.mpr ⟨hne, hCmem⟩, mem_inter.mpr ⟨haC, ha⟩⟩
  have hle : A.card ≤ (𝒞.erase C₀).card := by
    calc A.card
        ≤ ((𝒞.erase C₀).biUnion (fun C => C ∩ A)).card := card_le_card hsub
      _ ≤ ∑ C ∈ 𝒞.erase C₀, (C ∩ A).card := card_biUnion_le
      _ ≤ ∑ _C ∈ 𝒞.erase C₀, (1 : ℕ) :=
          sum_le_sum fun C hC => card_inter_chain_antichain_le_one (hchains C (mem_of_mem_erase hC)) hA
      _ = (𝒞.erase C₀).card := by simp
  have herase : (𝒞.erase C₀).card + 1 = 𝒞.card := Finset.card_erase_add_one hC₀
  linarith

/-- **Dilworth’s Theorem (1950) via Galvin’s (1994) Constructive Proof:**
for ANY finite poset `P` and ANY `k : ℕ`, if every antichain `A ⊆ P` has `A.card ≤ k`,
then `P` admits a cover by at most `k` chains `𝒞` (`𝒞.card ≤ k`, every `C ∈ 𝒞` is a chain
contained in `P`, and `P ⊆ 𝒞.biUnion id`)! -/
theorem dilworth_theorem [DecidableRel ((· ≤ ·) : α → α → Prop)] :
    ∀ (n : ℕ) (P : Finset α), P.card = n →
      ∀ (k : ℕ), (∀ A ⊆ P, IsAntichainOn A → A.card ≤ k) →
        ∃ 𝒞 : Finset (Finset α), 𝒞.card ≤ k ∧
          (∀ C ∈ 𝒞, C ⊆ P ∧ IsChainOn C) ∧ P ⊆ 𝒞.biUnion id := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro P hPn k hk
    rcases P.eq_empty_or_nonempty with rfl | hPne
    · refine ⟨∅, Nat.zero_le k, ?_, ?_⟩
      · intro C hC; exact (notMem_empty C hC).elim
      · intro x hx; exact (notMem_empty x hx).elim
    · -- Since `P` is nonempty, `{x}` is an antichain of size 1, so `1 ≤ k`.
      obtain ⟨m, hmP, hm_max⟩ := exists_maximal_finset P hPne
      have hk1 : 1 ≤ k := by
        have hsing : IsAntichainOn ({m} : Finset α) := fun x hx y hy hne => by
          rw [mem_singleton.mp hx, mem_singleton.mp hy] at hne
          exact (hne rfl).elim
        have hle := hk {m} (singleton_subset_iff.mpr hmP) hsing
        simpa using hle
      set P' := P.erase m
      have hP'lt : P'.card < n := by
        have hadd := Finset.card_erase_add_one hmP
        linarith
      -- Constructively test whether `P'` has an antichain of size `k` (via finite `P'.powerset`).
      by_cases hexk : ∃ A ∈ P'.powerset, IsAntichainOn A ∧ A.card = k
      · -- Apply IH to `P'` with the same bound `k`.
        obtain ⟨𝒞', h𝒞'card, h𝒞'ch, h𝒞'cov⟩ :=
          ih P'.card hP'lt P' rfl k (fun A hAP' hA => hk A (hAP'.trans (erase_subset m P)) hA)
        -- Since `P'` contains a `k`-antichain, weak duality forces `𝒞'.card = k`.
        obtain ⟨A₀, hA₀pow, hA₀anti, hA₀card⟩ := hexk
        have hge : k ≤ 𝒞'.card := hA₀card ▸
          card_antichain_le_chainCover (mem_powerset.mp hA₀pow) hA₀anti (fun C hC => (h𝒞'ch C hC).2) h𝒞'cov
        have h𝒞'eq : 𝒞'.card = k := le_antisymm h𝒞'card hge
        -- For each chain `C ∈ 𝒞'`, collect elements belonging to some `k`-antichain of `P'`.
        let S_of : Finset α → Finset α := fun C =>
          C.filter fun x => ∃ A ∈ P'.powerset, IsAntichainOn A ∧ A.card = k ∧ x ∈ A
        have hS_ne : ∀ C ∈ 𝒞', (S_of C).Nonempty := by
          intro C hC
          obtain ⟨a, ha⟩ := antichain_meets_every_chain (mem_powerset.mp hA₀pow) hA₀anti hA₀card
            h𝒞'eq (fun D hD => (h𝒞'ch D hD).2) h𝒞'cov C hC
          obtain ⟨haC, haA₀⟩ := mem_inter.mp ha
          exact ⟨a, mem_filter.mpr ⟨haC, A₀, hA₀pow, hA₀anti, hA₀card, haA₀⟩⟩
        have hS_chain : ∀ C ∈ 𝒞', IsChainOn (S_of C) := fun C hC x hx y hy =>
          (h𝒞'ch C hC).2 x (mem_filter.mp hx).1 y (mem_filter.mp hy).1
        -- Pick the unique maximum element `topOf C` of `S_of C` constructively via `Finset.max'`.
        -- Even simpler without `max'`: `exists_max_of_chain` gives the unique max element; use `S_of C`'s
        -- explicit maximal filter `topSet C := (S_of C).filter (fun x => ∀ y ∈ S_of C, y ≤ x)`!
        let topSet : Finset α → Finset α := fun C => (S_of C).filter fun x => ∀ y ∈ S_of C, y ≤ x
        have htop_card : ∀ C ∈ 𝒞', (topSet C).card = 1 := by
          intro C hC
          obtain ⟨t, htS, htmax⟩ := exists_max_of_chain (hS_chain C hC) (hS_ne C hC)
          have heq : topSet C = {t} := by
            ext x; simp only [topSet, mem_filter, mem_singleton]
            constructor
            · rintro ⟨hxS, hxmax⟩; exact le_antisymm (htmax x hxS) (hxmax t htS)
            · rintro rfl; exact ⟨htS, htmax⟩
          rw [heq, card_singleton]
        -- Build Galvin's top antichain `B = 𝒞'.biUnion topSet`!
        let B : Finset α := 𝒞'.biUnion topSet
        have hB_sub_P' : B ⊆ P' := by
          intro x hx
          obtain ⟨C, hC, hxtop⟩ := mem_biUnion.mp hx
          exact (h𝒞'ch C hC).1 (mem_filter.mp (mem_filter.mp hxtop).1).1
        -- Prove `B` is an antichain!
        have hB_anti : IsAntichainOn B := by
          intro x hx y hy hne hxy
          obtain ⟨Cx, hCx, hxtop⟩ := mem_biUnion.mp hx
          obtain ⟨Cy, hCy, hytop⟩ := mem_biUnion.mp hy
          have hyS := (mem_filter.mp hytop).1
          obtain ⟨_, A, hApow, hAanti, hAcard, hyA⟩ := mem_filter.mp hyS
          obtain ⟨z, hz⟩ := antichain_meets_every_chain (mem_powerset.mp hApow) hAanti hAcard
            h𝒞'eq (fun D hD => (h𝒞'ch D hD).2) h𝒞'cov Cx hCx
          obtain ⟨hzCx, hzA⟩ := mem_inter.mp hz
          have hzSx : z ∈ S_of Cx := mem_filter.mpr ⟨hzCx, A, hApow, hAanti, hAcard, hzA⟩
          have hzx : z ≤ x := (mem_filter.mp hxtop).2 z hzSx
          have hzy : z ≤ y := le_trans hzx hxy
          have hzy_eq : z = y := by
            by_contra hzne
            exact hAanti z hzA y hyA hzne hzy
          subst hzy_eq
          exact hne (le_antisymm hxy hzx)
        -- Prove `B.card = k` (because `topSet C` are singletons and pairwise disjoint via `hB_anti`? Wait: two chains could share a point!).
        -- Wait: if `x ∈ topSet C₁ ∩ topSet C₂` with `C₁ ≠ C₂`, then `x ∈ A` for a `k`-antichain `A`,
        -- so `A` meets `C₁` and `C₂` at the SAME element `x`, contradicting `A.card = k`!
        have htop_disj : ∀ C₁ ∈ 𝒞', ∀ C₂ ∈ 𝒞', C₁ ≠ C₂ → Disjoint (topSet C₁) (topSet C₂) := by
          intro C₁ hC₁ C₂ hC₂ hne
          rw [Finset.disjoint_left]
          intro x hx1 hx2
          obtain ⟨_, A, hApow, hAanti, hAcard, hxA⟩ := mem_filter.mp (mem_filter.mp hx1).1
          have hxC₁ : x ∈ C₁ := (mem_filter.mp (mem_filter.mp hx1).1).1
          have hxC₂ : x ∈ C₂ := (mem_filter.mp (mem_filter.mp hx2).1).1
          -- `A` meets every chain in `𝒞'`, and `{x} = C₁ ∩ A = C₂ ∩ A`, so `A ⊆ (𝒞'.erase C₁).biUnion (· ∩ A)`!
          have hsubA : A ⊆ (𝒞'.erase C₁).biUnion (fun C => C ∩ A) := by
            intro a ha
            by_cases hax : a = x
            · subst hax
              exact mem_biUnion.mpr ⟨C₂, mem_erase.mpr ⟨hne.symm, hC₂⟩, mem_inter.mpr ⟨hxC₂, ha⟩⟩
            · obtain ⟨C, hCmem, haC⟩ := mem_biUnion.mp (h𝒞'cov (mem_powerset.mp hApow ha))
              have hCne : C ≠ C₁ := by
                intro heq
                rw [heq] at haC
                have hle1 := card_inter_chain_antichain_le_one (h𝒞'ch C₁ hC₁).2 hAanti
                exact hax (Finset.card_le_one.mp hle1 a (mem_inter.mpr ⟨haC, ha⟩) x (mem_inter.mpr ⟨hxC₁, hxA⟩))
              exact mem_biUnion.mpr ⟨C, mem_erase.mpr ⟨hCne, hCmem⟩, mem_inter.mpr ⟨haC, ha⟩⟩
          have hleA : A.card ≤ (𝒞'.erase C₁).card := by
            calc A.card
                ≤ ((𝒞'.erase C₁).biUnion (fun C => C ∩ A)).card := card_le_card hsubA
              _ ≤ ∑ C ∈ 𝒞'.erase C₁, (C ∩ A).card := card_biUnion_le
              _ ≤ ∑ _C ∈ 𝒞'.erase C₁, (1 : ℕ) :=
                  sum_le_sum fun C hC => card_inter_chain_antichain_le_one (h𝒞'ch C (mem_of_mem_erase hC)).2 hAanti
              _ = (𝒞'.erase C₁).card := by simp
          have herase := Finset.card_erase_add_one hC₁
          linarith
        have hB_card : B.card = k := by
          rw [Finset.card_biUnion (fun C₁ hC₁ C₂ hC₂ hne => htop_disj C₁ hC₁ C₂ hC₂ hne)]
          calc ∑ C ∈ 𝒞', (topSet C).card
              = ∑ _C ∈ 𝒞', (1 : ℕ) := sum_congr rfl fun C hC => htop_card C hC
            _ = 𝒞'.card := by simp
            _ = k := h𝒞'eq
        -- Now `insert m B` has size `k + 1` inside `P`, so it CANNOT be an antichain!
        have hm_not_B : m ∉ B := fun hmB => (mem_erase.mp (hB_sub_P' hmB)).1 rfl
        have hnot_anti : ¬ IsAntichainOn (insert m B) := by
          intro hanti
          have hsubP : insert m B ⊆ P := insert_subset hmP (hB_sub_P'.trans (erase_subset m P))
          have hle := hk (insert m B) hsubP hanti
          rw [card_insert_of_notMem hm_not_B, hB_card] at hle
          linarith
        -- Extract `x₀ ∈ B` comparable to `m`; since `m` is maximal in `P`, `x₀ ≤ m`!
        have hex_cmp : ∃ x₀ ∈ B, x₀ ≤ m := by
          by_contra hnone
          apply hnot_anti
          intro x hx y hy hne hxy
          rcases mem_insert.mp hx with hxm | hxB <;> rcases mem_insert.mp hy with hym | hyB
          · exact hne (hxm.trans hym.symm)
          · have hyP : y ∈ P := erase_subset m P (hB_sub_P' hyB)
            rw [hxm] at hxy hne
            exact hne (hm_max y hyP hxy).symm
          · rw [hym] at hxy
            exact hnone ⟨x, hxB, hxy⟩
          · exact hB_anti x hxB y hyB hne hxy
        obtain ⟨x₀, hx₀B, hx₀m⟩ := hex_cmp
        obtain ⟨C₀, hC₀, hx₀top⟩ := mem_biUnion.mp hx₀B
        -- Build Galvin's chain `K = insert m (C₀.filter (· ≤ x₀))`!
        let K : Finset α := insert m (C₀.filter (· ≤ x₀))
        have hK_sub : K ⊆ P := by
          intro z hz
          rcases mem_insert.mp hz with rfl | hz'
          · exact hmP
          · exact erase_subset m P ((h𝒞'ch C₀ hC₀).1 (mem_filter.mp hz').1)
        have hK_chain : IsChainOn K := by
          intro x hx y hy
          rcases mem_insert.mp hx with rfl | hx' <;> rcases mem_insert.mp hy with rfl | hy'
          · exact Or.inl le_rfl
          · exact Or.inr (le_trans (mem_filter.mp hy').2 hx₀m)
          · exact Or.inl (le_trans (mem_filter.mp hx').2 hx₀m)
          · exact (h𝒞'ch C₀ hC₀).2 x (mem_filter.mp hx').1 y (mem_filter.mp hy').1
        -- Every antichain `A ⊆ P \ K` has size `≤ k - 1`!
        have hrem_anti : ∀ A ⊆ P \ K, IsAntichainOn A → A.card ≤ k - 1 := by
          intro A hAsdiff hAanti
          have hAP : A ⊆ P := hAsdiff.trans sdiff_subset
          have hle_k : A.card ≤ k := hk A hAP hAanti
          by_contra hgt
          have hAeq : A.card = k := by
            have hk_sub : k - 1 + 1 = k := Nat.sub_add_cancel hk1
            linarith
          have hm_notA : m ∉ A := fun hmA => (mem_sdiff.mp (hAsdiff hmA)).2 (mem_insert_self m _)
          have hAP' : A ⊆ P' := fun a ha => mem_erase.mpr ⟨fun h => hm_notA (h ▸ ha), hAP ha⟩
          obtain ⟨z, hz⟩ := antichain_meets_every_chain hAP' hAanti hAeq h𝒞'eq
            (fun D hD => (h𝒞'ch D hD).2) h𝒞'cov C₀ hC₀
          obtain ⟨hzC₀, hzA⟩ := mem_inter.mp hz
          have hzS : z ∈ S_of C₀ :=
            mem_filter.mpr ⟨hzC₀, A, mem_powerset.mpr hAP', hAanti, hAeq, hzA⟩
          have hzx₀ : z ≤ x₀ := (mem_filter.mp hx₀top).2 z hzS
          have hzK : z ∈ K := mem_insert_of_mem (mem_filter.mpr ⟨hzC₀, hzx₀⟩)
          exact (mem_sdiff.mp (hAsdiff hzA)).2 hzK
        -- Since `m ∈ K ∩ P`, `(P \ K).card < P.card = n`; apply IH with `k - 1`!
        have hsdiff_lt : (P \ K).card < n := by
          have hsub : P \ K ⊆ P.erase m := fun z hz =>
            mem_erase.mpr ⟨fun h => (mem_sdiff.mp hz).2 (h ▸ mem_insert_self m _), (mem_sdiff.mp hz).1⟩
          exact lt_of_le_of_lt (card_le_card hsub) hP'lt
        obtain ⟨𝒞_rem, h𝒞_rem_card, h𝒞_rem_ch, h𝒞_rem_cov⟩ :=
          ih (P \ K).card hsdiff_lt (P \ K) rfl (k - 1) hrem_anti
        refine ⟨insert K 𝒞_rem, ?_, ?_, ?_⟩
        · have hle1 : (insert K 𝒞_rem).card ≤ 𝒞_rem.card + 1 := card_insert_le K 𝒞_rem
          have hk_sub : k - 1 + 1 = k := Nat.sub_add_cancel hk1
          linarith
        · intro C hC
          rcases mem_insert.mp hC with rfl | hC'
          · exact ⟨hK_sub, hK_chain⟩
          · exact ⟨(h𝒞_rem_ch C hC').1.trans sdiff_subset, (h𝒞_rem_ch C hC').2⟩
        · intro z hz
          by_cases hzK : z ∈ K
          · exact mem_biUnion.mpr ⟨K, mem_insert_self K 𝒞_rem, hzK⟩
          · obtain ⟨C, hC, hzC⟩ := mem_biUnion.mp (h𝒞_rem_cov (mem_sdiff.mpr ⟨hz, hzK⟩))
            exact mem_biUnion.mpr ⟨C, mem_insert_of_mem hC, hzC⟩
      · -- No `k`-antichain exists in `P'`, so every antichain of `P'` has size `≤ k - 1`!
        have hP'_anti : ∀ A ⊆ P', IsAntichainOn A → A.card ≤ k - 1 := by
          intro A hAP' hAanti
          have hle_k : A.card ≤ k := hk A (hAP'.trans (erase_subset m P)) hAanti
          have hne_k : A.card ≠ k := fun heq => hexk ⟨A, mem_powerset.mpr hAP', hAanti, heq⟩
          exact Nat.le_sub_one_of_lt (lt_of_le_of_ne hle_k hne_k)
        obtain ⟨𝒞', h𝒞'card, h𝒞'ch, h𝒞'cov⟩ := ih P'.card hP'lt P' rfl (k - 1) hP'_anti
        refine ⟨insert ({m} : Finset α) 𝒞', ?_, ?_, ?_⟩
        · have hle1 : (insert ({m} : Finset α) 𝒞').card ≤ 𝒞'.card + 1 := card_insert_le _ _
          have hk_sub : k - 1 + 1 = k := Nat.sub_add_cancel hk1
          linarith
        · intro C hC
          rcases mem_insert.mp hC with rfl | hC'
          · refine ⟨singleton_subset_iff.mpr hmP, fun x hx y hy => ?_⟩
            rw [mem_singleton.mp hx, mem_singleton.mp hy]
            exact Or.inl le_rfl
          · exact ⟨(h𝒞'ch C hC').1.trans (erase_subset m P), (h𝒞'ch C hC').2⟩
        · intro z hz
          by_cases hzm : z = m
          · subst hzm
            exact mem_biUnion.mpr ⟨{z}, mem_insert_self _ _, mem_singleton_self z⟩
          · obtain ⟨C, hC, hzC⟩ := mem_biUnion.mp (h𝒞'cov (mem_erase.mpr ⟨hzm, hz⟩))
            exact mem_biUnion.mpr ⟨C, mem_insert_of_mem hC, hzC⟩

/-- **Exact Min–Max Duality Form of Dilworth’s Theorem:**
if `A₀ ⊆ P` is a maximum-size antichain of `P`, then `P` admits a chain cover `𝒞` with
EXACT cardinality `𝒞.card = A₀.card` (and every chain cover of `P` has size `≥ A₀.card`)! -/
theorem dilworth_minmax_duality [DecidableRel ((· ≤ ·) : α → α → Prop)] {P A₀ : Finset α}
    (hA₀sub : A₀ ⊆ P) (hA₀anti : IsAntichainOn A₀)
    (hmax : ∀ A ⊆ P, IsAntichainOn A → A.card ≤ A₀.card) :
    ∃ 𝒞 : Finset (Finset α), 𝒞.card = A₀.card ∧
      (∀ C ∈ 𝒞, C ⊆ P ∧ IsChainOn C) ∧ P ⊆ 𝒞.biUnion id := by
  obtain ⟨𝒞, hle, hch, hcov⟩ := dilworth_theorem P.card P rfl A₀.card hmax
  have hge := card_antichain_le_chainCover hA₀sub hA₀anti (fun C hC => (hch C hC).2) hcov
  exact ⟨𝒞, le_antisymm hle hge, hch, hcov⟩

end
end ExactFlickerTheorem.Research.PegBoardSprint33
