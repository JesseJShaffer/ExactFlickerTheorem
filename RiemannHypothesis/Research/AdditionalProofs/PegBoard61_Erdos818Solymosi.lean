import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Sort

set_option autoImplicit false

/-!
# Peg Board Point #61 — Erdős Problem 818 (Solymosi's Sum–Product Energy Bound)

Unconditional Lean 4.36 proof of `Erdos818.erdos_818.variants.solymosi` from
`FormalConjectures/ErdosProblems/818.lean`:

  `theorem erdos_818.variants.solymosi :`
  `    ∀ K : ℝ, 0 < K → ∃ c : ℝ, 0 < c ∧`
  `      ∀ A : Finset ℤ, 2 ≤ A.card → ((A + A).card : ℝ) ≤ K * (A.card : ℝ) →`
  `        c * (A.card : ℝ) ^ 2 / Real.log (A.card : ℝ) ≤ ((A * A).card : ℝ)`

Proof summary (Solymosi 2009):
1. Handle `2 ≤ A.card ≤ 4` directly from `1 ≤ (A * A).card` and `c ≤ Real.log 2 / 16`.
2. For `A.card ≥ 5`, choose the larger of the positive part `A₊` and negated negative part `A₋`
   to obtain a positive subset `P` with `2 ≤ P.card`, `A.card ≤ 3 * P.card`,
   `(P + P).card ≤ (A + A).card`, and `(P * P).card ≤ (A * A).card`.
3. Define multiplicative energy `E_mul P = ∑ q ∈ slopes P, (ray P q).card ^ 2` where
   `ray P q = {(a, b) ∈ P ×ˢ P | (b : ℚ) / a = q}`. The involution `((a, b), (c, d)) ↦ ((a, d), (c, b))`
   identifies `E_mul P = ∑ x ∈ P * P, (prodFiber P x).card ^ 2`, and Cauchy–Schwarz yields
   `(P.card ^ 2) ^ 2 ≤ (P * P).card * E_mul P`.
4. Dyadic pigeonhole over `0 ≤ j ≤ Nat.log 2 P.card` picks a bucket `bucket J` of `L` slopes with
   `2 ^ J ≤ (ray P q).card < 2 ^ (J + 1)` capturing at least `1 / (Nat.log 2 P.card + 1)` of `E_mul P`.
5. For `L ≥ 2`, ordering `bucket J` as `q₀ < q₁ < ⋯ < q_{L-1}` and mapping adjacent ray products
   `ray P q_i ×ˢ ray P q_{i+1}` via vector addition into `(P + P) ×ˢ (P + P)` is injective on each
   pair (by linear independence `q_i ≠ q_{i+1}`) and pairwise disjoint across `i` (each sum lies in
   the open slope sector `(q_i, q_{i+1})`), yielding `(L - 1) * (2 ^ J) ^ 2 ≤ (P + P).card ^ 2`.
6. Combining both `L = 1` and `L ≥ 2` gives `E_mul P ≤ 8 * (Nat.log 2 P.card + 1) * (P + P).card ^ 2`,
   hence `P.card ^ 4 ≤ 8 * (Nat.log 2 P.card + 1) * (P + P).card ^ 2 * (P * P).card`, closing the
   bound with `c = min (Real.log 2 / 16) (Real.log 2 / (1296 * K ^ 2))`.
-/

open scoped Pointwise

namespace Erdos818

section Helpers

private def slopes (P : Finset ℤ) : Finset ℚ :=
  (P ×ˢ P).image (fun p : ℤ × ℤ => (p.2 : ℚ) / (p.1 : ℚ))

private def ray (P : Finset ℤ) (q : ℚ) : Finset (ℤ × ℤ) :=
  (P ×ˢ P).filter (fun p => (p.2 : ℚ) / (p.1 : ℚ) = q)

private def prodFiber (P : Finset ℤ) (x : ℤ) : Finset (ℤ × ℤ) :=
  (P ×ˢ P).filter (fun p => p.1 * p.2 = x)

private def mulEnergy (P : Finset ℤ) : ℕ :=
  ∑ q ∈ slopes P, (ray P q).card ^ 2

private lemma sum_sq_fiber_eq_card_pairs {α β : Type*} [DecidableEq α] [DecidableEq β]
    (S : Finset α) (f : α → β) :
    ∑ b ∈ S.image f, (S.filter (fun a => f a = b)).card ^ 2 =
      ((S ×ˢ S).filter (fun p => f p.1 = f p.2)).card := by
  have hpart : (S ×ˢ S).filter (fun p => f p.1 = f p.2) =
      (S.image f).biUnion (fun b => S.filter (fun a => f a = b) ×ˢ S.filter (fun a => f a = b)) := by
    ext ⟨a₁, a₂⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion, Finset.mem_image]
    constructor
    · rintro ⟨⟨ha₁, ha₂⟩, hfeq⟩
      exact ⟨f a₁, ⟨a₁, ha₁, rfl⟩, ⟨ha₁, rfl⟩, ⟨ha₂, hfeq.symm⟩⟩
    · rintro ⟨b, -, ⟨ha₁, h1⟩, ⟨ha₂, h2⟩⟩
      exact ⟨⟨ha₁, ha₂⟩, h1.trans h2.symm⟩
  have hdisj : Set.PairwiseDisjoint (↑(S.image f) : Set β)
      (fun b => S.filter (fun a => f a = b) ×ˢ S.filter (fun a => f a = b)) := by
    intro b₁ _ b₂ _ hne
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    simp only [Finset.mem_product, Finset.mem_filter] at hp₁ hp₂
    exact hne (hp₁.1.2.symm.trans hp₂.1.2)
  rw [hpart, Finset.card_biUnion hdisj]
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.card_product, sq]

private lemma mul_eq_image_prod (P : Finset ℤ) :
    P * P = (P ×ˢ P).image (fun p : ℤ × ℤ => p.1 * p.2) := by
  ext x
  simp only [Finset.mem_mul, Finset.mem_image, Finset.mem_product, Prod.exists]
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨a, b, ⟨ha, hb⟩, rfl⟩
  · rintro ⟨a, b, ⟨ha, hb⟩, rfl⟩
    exact ⟨a, ha, b, hb, rfl⟩

private lemma mulEnergy_eq_sum_prodFiber_sq (P : Finset ℤ) (hpos : ∀ x ∈ P, 0 < x) :
    mulEnergy P = ∑ x ∈ P * P, (prodFiber P x).card ^ 2 := by
  have h1 : mulEnergy P =
      (((P ×ˢ P) ×ˢ (P ×ˢ P)).filter
        (fun t => (t.1.2 : ℚ) / (t.1.1 : ℚ) = (t.2.2 : ℚ) / (t.2.1 : ℚ))).card :=
    sum_sq_fiber_eq_card_pairs (P ×ˢ P) (fun p : ℤ × ℤ => (p.2 : ℚ) / (p.1 : ℚ))
  have h2 : ∑ x ∈ P * P, (prodFiber P x).card ^ 2 =
      (((P ×ˢ P) ×ˢ (P ×ˢ P)).filter
        (fun t => t.1.1 * t.1.2 = t.2.1 * t.2.2)).card := by
    rw [mul_eq_image_prod P]
    exact sum_sq_fiber_eq_card_pairs (P ×ˢ P) (fun p : ℤ × ℤ => p.1 * p.2)
  rw [h1, h2]
  refine Finset.card_bij (fun t _ => ((t.1.1, t.2.2), (t.2.1, t.1.2))) ?_ ?_ ?_
  · intro t ht
    simp only [Finset.mem_filter, Finset.mem_product] at ht ⊢
    rcases ht with ⟨⟨⟨ha, hb⟩, ⟨hc, hd⟩⟩, hdiv⟩
    refine ⟨⟨⟨ha, hd⟩, ⟨hc, hb⟩⟩, ?_⟩
    have ha_ne : (t.1.1 : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt (hpos _ ha))
    have hc_ne : (t.2.1 : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt (hpos _ hc))
    rw [div_eq_div_iff ha_ne hc_ne] at hdiv
    have hq : ((t.1.1 * t.2.2 : ℤ) : ℚ) = ((t.2.1 * t.1.2 : ℤ) : ℚ) := by
      push_cast
      linarith
    exact_mod_cast hq
  · intro t₁ _ t₂ _ heq
    rcases t₁ with ⟨⟨a₁, b₁⟩, ⟨c₁, d₁⟩⟩
    rcases t₂ with ⟨⟨a₂, b₂⟩, ⟨c₂, d₂⟩⟩
    simp only [Prod.mk.injEq] at heq
    rcases heq with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
    rfl
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_product] at hu
    rcases hu with ⟨⟨⟨ha, hd⟩, ⟨hc, hb⟩⟩, hprod⟩
    refine ⟨((u.1.1, u.2.2), (u.2.1, u.1.2)), ?_, by rfl⟩
    simp only [Finset.mem_filter, Finset.mem_product]
    refine ⟨⟨⟨ha, hb⟩, ⟨hc, hd⟩⟩, ?_⟩
    have ha_ne : (u.1.1 : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt (hpos _ ha))
    have hc_ne : (u.2.1 : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt (hpos _ hc))
    rw [div_eq_div_iff ha_ne hc_ne]
    have hq : ((u.1.1 * u.1.2 : ℤ) : ℚ) = ((u.2.1 * u.2.2 : ℤ) : ℚ) := by exact_mod_cast hprod
    push_cast at hq
    linarith

private lemma finset_sq_sum_le_card_mul_sum_sq {α : Type*} (s : Finset α) (f : α → ℝ) :
    (∑ x ∈ s, f x) ^ 2 ≤ (s.card : ℝ) * ∑ x ∈ s, f x ^ 2 := by
  have h0 : 0 ≤ ∑ x ∈ s, ∑ y ∈ s, (f x - f y) ^ 2 :=
    Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  have hexpand : ∑ x ∈ s, ∑ y ∈ s, (f x - f y) ^ 2 =
      2 * (s.card : ℝ) * ∑ x ∈ s, f x ^ 2 - 2 * (∑ x ∈ s, f x) ^ 2 := by
    have h1 : ∀ x ∈ s, ∑ y ∈ s, (f x - f y) ^ 2 =
        (s.card : ℝ) * f x ^ 2 - 2 * f x * ∑ y ∈ s, f y + ∑ y ∈ s, f y ^ 2 := by
      intro x _
      have hterm : ∀ y ∈ s, (f x - f y) ^ 2 = f x ^ 2 - 2 * f x * f y + f y ^ 2 := fun y _ => by
        ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    have hcross : ∑ x ∈ s, 2 * f x * ∑ y ∈ s, f y = 2 * (∑ x ∈ s, f x) ^ 2 := by
      rw [← Finset.sum_mul, ← Finset.mul_sum]
      ring
    rw [hcross]
    ring
  linarith

private lemma cauchy_schwarz_mulEnergy (P : Finset ℤ) (hpos : ∀ x ∈ P, 0 < x) :
    (P.card : ℝ) ^ 4 ≤ ((P * P).card : ℝ) * (mulEnergy P : ℝ) := by
  have hsum_card : ∑ x ∈ P * P, (prodFiber P x).card = P.card ^ 2 := by
    have hpart : (P ×ˢ P).card = ∑ x ∈ P * P, (prodFiber P x).card := by
      rw [mul_eq_image_prod P]
      exact Finset.card_eq_sum_card_image (fun p : ℤ × ℤ => p.1 * p.2) (P ×ˢ P)
    rw [← hpart, Finset.card_product, sq]
  have hcs := finset_sq_sum_le_card_mul_sum_sq (P * P)
    (fun x : ℤ => ((prodFiber P x).card : ℝ))
  have hsum_real : ∑ x ∈ P * P, ((prodFiber P x).card : ℝ) = (P.card : ℝ) ^ 2 := by
    exact_mod_cast hsum_card
  have hsq_real : ∑ x ∈ P * P, ((prodFiber P x).card : ℝ) ^ 2 = (mulEnergy P : ℝ) := by
    rw [mulEnergy_eq_sum_prodFiber_sq P hpos]
    push_cast
    rfl
  rw [hsum_real, hsq_real] at hcs
  have h4 : ((P.card : ℝ) ^ 2) ^ 2 = (P.card : ℝ) ^ 4 := by ring
  linarith

private lemma ray_card_pos_and_le (P : Finset ℤ) (hpos : ∀ x ∈ P, 0 < x)
    {q : ℚ} (hq : q ∈ slopes P) :
    1 ≤ (ray P q).card ∧ (ray P q).card ≤ P.card := by
  constructor
  · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
    exact Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, rfl⟩⟩
  · have hsub : (ray P q).image Prod.fst ⊆ P := by
      intro x hx
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
      exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
    have hinj : Set.InjOn Prod.fst (ray P q : Set (ℤ × ℤ)) := by
      intro p₁ hp₁ p₂ hp₂ hfsteq
      simp only [Finset.mem_coe, ray, Finset.mem_filter, Finset.mem_product] at hp₁ hp₂
      have ha_ne : (p₁.1 : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt (hpos _ hp₁.1.1))
      have hdiv : (p₁.2 : ℚ) / (p₁.1 : ℚ) = (p₂.2 : ℚ) / (p₁.1 : ℚ) := by
        rw [hp₁.2, ← hp₂.2, hfsteq]
      have h2q : (p₁.2 : ℚ) = (p₂.2 : ℚ) := by
        have := congrArg (· * (p₁.1 : ℚ)) hdiv
        simp only [div_mul_cancel₀ _ ha_ne] at this
        exact this
      have h2 : p₁.2 = p₂.2 := by exact_mod_cast h2q
      exact Prod.ext hfsteq h2
    rw [← Finset.card_image_of_injOn hinj]
    exact Finset.card_le_card hsub

private lemma card_le_card_add_self (P : Finset ℤ) (hne : P.Nonempty) :
    P.card ≤ (P + P).card := by
  obtain ⟨a₀, ha₀⟩ := hne
  have hsub : P.image (fun x => x + a₀) ⊆ P + P := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    exact Finset.add_mem_add hx ha₀
  have hinj : Function.Injective (fun x : ℤ => x + a₀) := add_left_injective a₀
  rw [← Finset.card_image_of_injective P hinj]
  exact Finset.card_le_card hsub

private lemma add_ray_injOn {P : Finset ℤ} (hpos : ∀ x ∈ P, 0 < x)
    {q₀ q₁ : ℚ} (hq : q₀ < q₁) :
    Set.InjOn (fun uv : (ℤ × ℤ) × (ℤ × ℤ) => (uv.1.1 + uv.2.1, uv.1.2 + uv.2.2))
      ((ray P q₀ ×ˢ ray P q₁ : Finset ((ℤ × ℤ) × (ℤ × ℤ))) : Set ((ℤ × ℤ) × (ℤ × ℤ))) := by
  intro ⟨u₁, v₁⟩ h₁ ⟨u₂, v₂⟩ h₂ heq
  simp only [Finset.mem_coe, Finset.mem_product, ray, Finset.mem_filter] at h₁ h₂
  simp only [Prod.mk.injEq] at heq
  have hu1_ne : (u₁.1 : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt (hpos _ h₁.1.1.1))
  have hv1_ne : (v₁.1 : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt (hpos _ h₁.2.1.1))
  have hu2_ne : (u₂.1 : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt (hpos _ h₂.1.1.1))
  have hv2_ne : (v₂.1 : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt (hpos _ h₂.2.1.1))
  have hb1 : (u₁.2 : ℚ) = q₀ * (u₁.1 : ℚ) := (div_eq_iff hu1_ne).mp h₁.1.2
  have hd1 : (v₁.2 : ℚ) = q₁ * (v₁.1 : ℚ) := (div_eq_iff hv1_ne).mp h₁.2.2
  have hb2 : (u₂.2 : ℚ) = q₀ * (u₂.1 : ℚ) := (div_eq_iff hu2_ne).mp h₂.1.2
  have hd2 : (v₂.2 : ℚ) = q₁ * (v₂.1 : ℚ) := (div_eq_iff hv2_ne).mp h₂.2.2
  have hx : (u₁.1 : ℚ) + (v₁.1 : ℚ) = (u₂.1 : ℚ) + (v₂.1 : ℚ) := by
    have : ((u₁.1 + v₁.1 : ℤ) : ℚ) = ((u₂.1 + v₂.1 : ℤ) : ℚ) := by exact_mod_cast heq.1
    push_cast at this
    exact this
  have hy : (u₁.2 : ℚ) + (v₁.2 : ℚ) = (u₂.2 : ℚ) + (v₂.2 : ℚ) := by
    have : ((u₁.2 + v₁.2 : ℤ) : ℚ) = ((u₂.2 + v₂.2 : ℤ) : ℚ) := by exact_mod_cast heq.2
    push_cast at this
    exact this
  have hdiff : (q₀ - q₁) * ((u₁.1 : ℚ) - (u₂.1 : ℚ)) = 0 := by
    have hsub : (v₁.1 : ℚ) - (v₂.1 : ℚ) = -((u₁.1 : ℚ) - (u₂.1 : ℚ)) := by linarith
    calc
      (q₀ - q₁) * ((u₁.1 : ℚ) - (u₂.1 : ℚ))
          = q₀ * ((u₁.1 : ℚ) - (u₂.1 : ℚ)) + q₁ * (-((u₁.1 : ℚ) - (u₂.1 : ℚ))) := by ring
      _ = q₀ * ((u₁.1 : ℚ) - (u₂.1 : ℚ)) + q₁ * ((v₁.1 : ℚ) - (v₂.1 : ℚ)) := by rw [← hsub]
      _ = (q₀ * (u₁.1 : ℚ) + q₁ * (v₁.1 : ℚ)) - (q₀ * (u₂.1 : ℚ) + q₁ * (v₂.1 : ℚ)) := by ring
      _ = (u₁.2 : ℚ) + (v₁.2 : ℚ) - ((u₂.2 : ℚ) + (v₂.2 : ℚ)) := by rw [hb1, hd1, hb2, hd2]
      _ = 0 := by linarith
  have hqne : q₀ - q₁ ≠ 0 := sub_ne_zero.mpr (ne_of_lt hq)
  have hu1_eq_q : (u₁.1 : ℚ) = (u₂.1 : ℚ) := sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hqne)
  have hv1_eq_q : (v₁.1 : ℚ) = (v₂.1 : ℚ) := by linarith
  have hu2_eq_q : (u₁.2 : ℚ) = (u₂.2 : ℚ) := by rw [hb1, hb2, hu1_eq_q]
  have hv2_eq_q : (v₁.2 : ℚ) = (v₂.2 : ℚ) := by rw [hd1, hd2, hv1_eq_q]
  have hu1_eq : u₁.1 = u₂.1 := by exact_mod_cast hu1_eq_q
  have hv1_eq : v₁.1 = v₂.1 := by exact_mod_cast hv1_eq_q
  have hu2_eq : u₁.2 = u₂.2 := by exact_mod_cast hu2_eq_q
  have hv2_eq : v₁.2 = v₂.2 := by exact_mod_cast hv2_eq_q
  exact Prod.ext (Prod.ext hu1_eq hu2_eq) (Prod.ext hv1_eq hv2_eq)

private lemma wedge_slope_bounds {P : Finset ℤ} (hpos : ∀ x ∈ P, 0 < x)
    {q₀ q₁ : ℚ} (hq : q₀ < q₁) {u v : ℤ × ℤ}
    (hu : u ∈ ray P q₀) (hv : v ∈ ray P q₁) :
    q₀ < ((u.2 + v.2 : ℤ) : ℚ) / ((u.1 + v.1 : ℤ) : ℚ) ∧
      ((u.2 + v.2 : ℤ) : ℚ) / ((u.1 + v.1 : ℤ) : ℚ) < q₁ := by
  simp only [ray, Finset.mem_filter, Finset.mem_product] at hu hv
  have hu1_pos : (0 : ℚ) < (u.1 : ℚ) := by exact_mod_cast (hpos _ hu.1.1)
  have hv1_pos : (0 : ℚ) < (v.1 : ℚ) := by exact_mod_cast (hpos _ hv.1.1)
  have hsum_pos : (0 : ℚ) < ((u.1 + v.1 : ℤ) : ℚ) := by push_cast; linarith
  have hb : (u.2 : ℚ) = q₀ * (u.1 : ℚ) := (div_eq_iff (ne_of_gt hu1_pos)).mp hu.2
  have hd : (v.2 : ℚ) = q₁ * (v.1 : ℚ) := (div_eq_iff (ne_of_gt hv1_pos)).mp hv.2
  constructor
  · rw [lt_div_iff₀ hsum_pos]
    push_cast
    rw [hb, hd]
    nlinarith
  · rw [div_lt_iff₀ hsum_pos]
    push_cast
    rw [hb, hd]
    nlinarith

private lemma wedge_sumset_bound (P : Finset ℤ) (hpos : ∀ x ∈ P, 0 < x)
    (Q : Finset ℚ) (J : ℕ) (hQ : ∀ q ∈ Q, 2 ^ J ≤ (ray P q).card) :
    (Q.card - 1) * (2 ^ J) ^ 2 ≤ (P + P).card ^ 2 := by
  set L : ℕ := Q.card
  rcases le_or_gt L 1 with hL1 | hL2
  · have h0 : L - 1 = 0 := Nat.sub_eq_zero_of_le hL1
    rw [h0, zero_mul]
    exact Nat.zero_le _
  · let e : Fin L ≃o Q := Q.orderIsoOfFin rfl
    let q : Fin L → ℚ := fun i => (e i).1
    have hq_strict : StrictMono q := fun i j hij => e.strictMono hij
    have hq_mem : ∀ i : Fin L, q i ∈ Q := fun i => (e i).2
    let idx0 : Fin (L - 1) → Fin L := fun i =>
      ⟨i.1, lt_of_lt_of_le i.2 (Nat.sub_le L 1)⟩
    let idx1 : Fin (L - 1) → Fin L := fun i =>
      ⟨i.1 + 1, by
        have hlt : i.1 < L - 1 := i.2
        have hle : 1 ≤ L := by linarith
        have hadd := Nat.sub_add_cancel hle
        linarith⟩
    have hq_step : ∀ i : Fin (L - 1), q (idx0 i) < q (idx1 i) := fun i =>
      hq_strict (show idx0 i < idx1 i from Nat.lt_succ_self i.1)
    let W : Fin (L - 1) → Finset (ℤ × ℤ) := fun i =>
      (ray P (q (idx0 i)) ×ˢ ray P (q (idx1 i))).image
        (fun uv => (uv.1.1 + uv.2.1, uv.1.2 + uv.2.2))
    have hW_sub : ∀ i : Fin (L - 1), W i ⊆ (P + P) ×ˢ (P + P) := by
      intro i w hw
      obtain ⟨⟨u, v⟩, huv, rfl⟩ := Finset.mem_image.mp hw
      simp only [Finset.mem_product, ray, Finset.mem_filter] at huv ⊢
      exact ⟨Finset.add_mem_add huv.1.1.1 huv.2.1.1, Finset.add_mem_add huv.1.1.2 huv.2.1.2⟩
    have hW_disj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin (L - 1))) : Set (Fin (L - 1))) W := by
      intro i _ j _ hij
      simp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro w hwi hwj
      obtain ⟨⟨u₁, v₁⟩, huv₁, rfl⟩ := Finset.mem_image.mp hwi
      obtain ⟨⟨u₂, v₂⟩, huv₂, hw_eq⟩ := Finset.mem_image.mp hwj
      have hb₁ := wedge_slope_bounds hpos (hq_step i)
        (Finset.mem_product.mp huv₁).1 (Finset.mem_product.mp huv₁).2
      have hb₂ := wedge_slope_bounds hpos (hq_step j)
        (Finset.mem_product.mp huv₂).1 (Finset.mem_product.mp huv₂).2
      have hw_slope : ((u₂.2 + v₂.2 : ℤ) : ℚ) / ((u₂.1 + v₂.1 : ℤ) : ℚ) =
          ((u₁.2 + v₁.2 : ℤ) : ℚ) / ((u₁.1 + v₁.1 : ℤ) : ℚ) := by
        simp only [Prod.mk.injEq] at hw_eq
        rw [hw_eq.1, hw_eq.2]
      rw [hw_slope] at hb₂
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · have hle : idx1 i ≤ idx0 j := show i.1 + 1 ≤ j.1 from hlt
        have hqle : q (idx1 i) ≤ q (idx0 j) := hq_strict.monotone hle
        linarith
      · have hle : idx1 j ≤ idx0 i := show j.1 + 1 ≤ i.1 from hgt
        have hqle : q (idx1 j) ≤ q (idx0 i) := hq_strict.monotone hle
        linarith
    have hW_card : ∀ i : Fin (L - 1), (2 ^ J) ^ 2 ≤ (W i).card := by
      intro i
      rw [Finset.card_image_of_injOn (add_ray_injOn hpos (hq_step i)), Finset.card_product, sq]
      exact Nat.mul_le_mul (hQ _ (hq_mem (idx0 i))) (hQ _ (hq_mem (idx1 i)))
    have hbi_sub : (Finset.univ : Finset (Fin (L - 1))).biUnion W ⊆ (P + P) ×ˢ (P + P) :=
      Finset.biUnion_subset.mpr (fun i _ => hW_sub i)
    calc
      (L - 1) * (2 ^ J) ^ 2 = ∑ _i : Fin (L - 1), (2 ^ J) ^ 2 := by simp
      _ ≤ ∑ i : Fin (L - 1), (W i).card := Finset.sum_le_sum (fun i _ => hW_card i)
      _ = ((Finset.univ : Finset (Fin (L - 1))).biUnion W).card :=
        (Finset.card_biUnion hW_disj).symm
      _ ≤ ((P + P) ×ˢ (P + P)).card := Finset.card_le_card hbi_sub
      _ = (P + P).card ^ 2 := by rw [Finset.card_product, sq]

private lemma solymosi_positive (P : Finset ℤ) (hpos : ∀ x ∈ P, 0 < x) (hP : 2 ≤ P.card) :
    (P.card : ℝ) ^ 4 ≤
      8 * ((Nat.log 2 P.card : ℝ) + 1) * ((P + P).card : ℝ) ^ 2 * ((P * P).card : ℝ) := by
  set K : ℕ := Nat.log 2 P.card
  let bucket : ℕ → Finset ℚ := fun j =>
    (slopes P).filter (fun q => Nat.log 2 (ray P q).card = j)
  have hcover : slopes P = (Finset.range (K + 1)).biUnion bucket := by
    ext q
    simp only [Finset.mem_biUnion, Finset.mem_range, bucket, Finset.mem_filter]
    constructor
    · intro hq
      have hle : (ray P q).card ≤ P.card := (ray_card_pos_and_le P hpos hq).2
      have hlog : Nat.log 2 (ray P q).card ≤ K := Nat.log_mono_right hle
      exact ⟨Nat.log 2 (ray P q).card, Nat.lt_succ_of_le hlog, hq, rfl⟩
    · rintro ⟨_, _, hq, _⟩
      exact hq
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range (K + 1)) : Set ℕ) bucket := by
    intro j₁ _ j₂ _ hne
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro q h1 h2
    exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have henergy_split : mulEnergy P =
      ∑ j ∈ Finset.range (K + 1), ∑ q ∈ bucket j, (ray P q).card ^ 2 := by
    unfold mulEnergy
    rw [hcover, Finset.sum_biUnion hdisj]
  have hne_range : (Finset.range (K + 1)).Nonempty :=
    ⟨0, Finset.mem_range.mpr (Nat.succ_pos K)⟩
  obtain ⟨J, -, hJmax⟩ := Finset.exists_max_image (Finset.range (K + 1))
    (fun j => ∑ q ∈ bucket j, (ray P q).card ^ 2) hne_range
  have henergy_pigeon : mulEnergy P ≤ (K + 1) * ∑ q ∈ bucket J, (ray P q).card ^ 2 := by
    rw [henergy_split]
    calc
      ∑ j ∈ Finset.range (K + 1), ∑ q ∈ bucket j, (ray P q).card ^ 2
          ≤ ∑ _j ∈ Finset.range (K + 1), ∑ q ∈ bucket J, (ray P q).card ^ 2 :=
        Finset.sum_le_sum (fun j hj => hJmax j hj)
      _ = (K + 1) * ∑ q ∈ bucket J, (ray P q).card ^ 2 := by simp
  have hbucket_bound : ∑ q ∈ bucket J, (ray P q).card ^ 2 ≤ 8 * (P + P).card ^ 2 := by
    set L : ℕ := (bucket J).card
    rcases le_or_gt L 1 with hL1 | hL2
    · have hterm : ∀ q ∈ bucket J, (ray P q).card ^ 2 ≤ P.card ^ 2 := by
        intro q hq
        have hle := (ray_card_pos_and_le P hpos (Finset.mem_filter.mp hq).1).2
        exact Nat.pow_le_pow_left hle 2
      have hP_le : P.card ≤ (P + P).card :=
        card_le_card_add_self P (Finset.card_pos.mp (by linarith))
      calc
        ∑ q ∈ bucket J, (ray P q).card ^ 2 ≤ ∑ _q ∈ bucket J, P.card ^ 2 :=
          Finset.sum_le_sum hterm
        _ = L * P.card ^ 2 := by simp [L]
        _ ≤ 1 * P.card ^ 2 := Nat.mul_le_mul_right _ hL1
        _ = P.card ^ 2 := one_mul _
        _ ≤ (P + P).card ^ 2 := Nat.pow_le_pow_left hP_le 2
        _ ≤ 8 * (P + P).card ^ 2 := Nat.le_mul_of_pos_left _ (by norm_num)
    · have hQ_low : ∀ q ∈ bucket J, 2 ^ J ≤ (ray P q).card := by
        intro q hq
        have hq_mem := (Finset.mem_filter.mp hq).1
        have hq_log := (Finset.mem_filter.mp hq).2
        have hne0 : (ray P q).card ≠ 0 :=
          ne_of_gt ((ray_card_pos_and_le P hpos hq_mem).1)
        rw [← hq_log]
        exact Nat.pow_log_le_self 2 hne0
      have hQ_up : ∀ q ∈ bucket J, (ray P q).card ^ 2 ≤ 4 * (2 ^ J) ^ 2 := by
        intro q hq
        have hq_log := (Finset.mem_filter.mp hq).2
        have hlt : (ray P q).card < 2 ^ (J + 1) := by
          rw [← hq_log]
          exact Nat.lt_pow_succ_log_self (by norm_num) _
        have hle : (ray P q).card ≤ 2 ^ (J + 1) := le_of_lt hlt
        have hsq : (ray P q).card ^ 2 ≤ (2 ^ (J + 1)) ^ 2 := Nat.pow_le_pow_left hle 2
        have heq : (2 ^ (J + 1)) ^ 2 = 4 * (2 ^ J) ^ 2 := by rw [pow_succ]; ring
        exact heq ▸ hsq
      have hL_le : L ≤ 2 * (L - 1) := by
        have hsub : 1 ≤ L := by linarith
        have hadd := Nat.sub_add_cancel hsub
        linarith
      have hwedge := wedge_sumset_bound P hpos (bucket J) J hQ_low
      calc
        ∑ q ∈ bucket J, (ray P q).card ^ 2
            ≤ ∑ _q ∈ bucket J, 4 * (2 ^ J) ^ 2 := Finset.sum_le_sum hQ_up
        _ = L * (4 * (2 ^ J) ^ 2) := by simp [L]
        _ ≤ (2 * (L - 1)) * (4 * (2 ^ J) ^ 2) := Nat.mul_le_mul_right _ hL_le
        _ = 8 * ((L - 1) * (2 ^ J) ^ 2) := by ring
        _ ≤ 8 * (P + P).card ^ 2 := Nat.mul_le_mul_left 8 hwedge
  have henergy_nat : mulEnergy P ≤ 8 * (K + 1) * (P + P).card ^ 2 := by
    calc
      mulEnergy P ≤ (K + 1) * ∑ q ∈ bucket J, (ray P q).card ^ 2 := henergy_pigeon
      _ ≤ (K + 1) * (8 * (P + P).card ^ 2) := Nat.mul_le_mul_left (K + 1) hbucket_bound
      _ = 8 * (K + 1) * (P + P).card ^ 2 := by ring
  have henergy_real : (mulEnergy P : ℝ) ≤ 8 * ((K : ℝ) + 1) * ((P + P).card : ℝ) ^ 2 := by
    have h : (mulEnergy P : ℝ) ≤ ((8 * (K + 1) * (P + P).card ^ 2 : ℕ) : ℝ) := by
      exact_mod_cast henergy_nat
    push_cast at h
    exact h
  have hcs := cauchy_schwarz_mulEnergy P hpos
  have hprod_nonneg : (0 : ℝ) ≤ ((P * P).card : ℝ) := Nat.cast_nonneg _
  calc
    (P.card : ℝ) ^ 4 ≤ ((P * P).card : ℝ) * (mulEnergy P : ℝ) := hcs
    _ ≤ ((P * P).card : ℝ) * (8 * ((K : ℝ) + 1) * ((P + P).card : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_left henergy_real hprod_nonneg
    _ = 8 * ((K : ℝ) + 1) * ((P + P).card : ℝ) ^ 2 * ((P * P).card : ℝ) := by ring

private lemma nat_log_add_one_le_real_log {m : ℕ} (hm : 2 ≤ m) :
    ((Nat.log 2 m : ℝ) + 1) ≤ (2 / Real.log 2) * Real.log (m : ℝ) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1_le : 1 ≤ Nat.log 2 m :=
    Nat.le_log_of_pow_le (by norm_num) (by simpa using hm)
  have hpow_le : 2 ^ Nat.log 2 m ≤ m := Nat.pow_log_le_self 2 (by linarith)
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ Nat.log 2 m := by positivity
  have hlog_le : Real.log ((2 : ℝ) ^ Nat.log 2 m) ≤ Real.log (m : ℝ) :=
    Real.log_le_log hpow_pos (by exact_mod_cast hpow_le)
  rw [Real.log_pow] at hlog_le
  have h1_real : (1 : ℝ) ≤ (Nat.log 2 m : ℝ) := by exact_mod_cast h1_le
  rw [div_mul_eq_mul_div, le_div_iff₀ hlog2_pos]
  nlinarith

private lemma exists_pos_part (A : Finset ℤ) (hA : 5 ≤ A.card) :
    ∃ P : Finset ℤ, (∀ x ∈ P, 0 < x) ∧ 2 ≤ P.card ∧ P.card ≤ A.card ∧
      A.card ≤ 3 * P.card ∧ (P + P).card ≤ (A + A).card ∧ (P * P).card ≤ (A * A).card := by
  let Apos : Finset ℤ := A.filter (fun x => 0 < x)
  let AnegRaw : Finset ℤ := A.filter (fun x => x < 0)
  let Aneg : Finset ℤ := AnegRaw.image (fun x => -x)
  have hAneg_card : Aneg.card = AnegRaw.card :=
    Finset.card_image_of_injective AnegRaw neg_injective
  have hcover : A ⊆ Apos ∪ AnegRaw ∪ {0} := by
    intro x hx
    simp only [Finset.mem_union, Finset.mem_singleton, Apos, AnegRaw, Finset.mem_filter]
    rcases lt_trichotomy x 0 with hlt | rfl | hgt
    · exact Or.inl (Or.inr ⟨hx, hlt⟩)
    · exact Or.inr rfl
    · exact Or.inl (Or.inl ⟨hx, hgt⟩)
  have hcard_sum : A.card ≤ Apos.card + Aneg.card + 1 := by
    calc
      A.card ≤ (Apos ∪ AnegRaw ∪ {0}).card := Finset.card_le_card hcover
      _ ≤ (Apos ∪ AnegRaw).card + ({0} : Finset ℤ).card := Finset.card_union_le _ _
      _ ≤ Apos.card + AnegRaw.card + 1 := by
        have := Finset.card_union_le Apos AnegRaw
        simp only [Finset.card_singleton]
        linarith
      _ = Apos.card + Aneg.card + 1 := by rw [hAneg_card]
  rcases le_or_gt Aneg.card Apos.card with hge | hlt
  · refine ⟨Apos, fun x hx => (Finset.mem_filter.mp hx).2, by linarith,
      Finset.card_le_card (Finset.filter_subset _ A), by linarith, ?_, ?_⟩
    · exact Finset.card_le_card (Finset.add_subset_add (Finset.filter_subset _ A)
        (Finset.filter_subset _ A))
    · exact Finset.card_le_card (Finset.mul_subset_mul (Finset.filter_subset _ A)
        (Finset.filter_subset _ A))
  · refine ⟨Aneg, ?_, by linarith, ?_, by linarith, ?_, ?_⟩
    · intro x hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      have hy0 : y < 0 := (Finset.mem_filter.mp hy).2
      linarith
    · rw [hAneg_card]
      exact Finset.card_le_card (Finset.filter_subset _ A)
    · have hsub : Aneg + Aneg ⊆ (A + A).image (fun x => -x) := by
        intro z hz
        obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.mp hz
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hu
        obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hv
        refine Finset.mem_image.mpr ⟨a + b, Finset.add_mem_add
          (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hb).1, by ring⟩
      calc
        (Aneg + Aneg).card ≤ ((A + A).image (fun x => -x)).card := Finset.card_le_card hsub
        _ = (A + A).card := Finset.card_image_of_injective (A + A) neg_injective
    · have hsub : Aneg * Aneg ⊆ A * A := by
        intro z hz
        obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_mul.mp hz
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hu
        obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hv
        have heq : (-a) * (-b) = a * b := by ring
        rw [heq]
        exact Finset.mul_mem_mul (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hb).1
      exact Finset.card_le_card hsub

end Helpers

/--
This was proved by Solymosi [So09d], in the strong form
$$\lvert AA\rvert \gg \frac{\lvert A\rvert^2}{\log \lvert A\rvert}.$$
-/
theorem erdos_818.variants.solymosi :
    ∀ K : ℝ, 0 < K → ∃ c : ℝ, 0 < c ∧
      ∀ A : Finset ℤ, 2 ≤ A.card → ((A + A).card : ℝ) ≤ K * (A.card : ℝ) →
        c * (A.card : ℝ) ^ 2 / Real.log (A.card : ℝ) ≤ ((A * A).card : ℝ) := by
  intro K hK
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨min (Real.log 2 / 16) (Real.log 2 / (1296 * K ^ 2)), by positivity, ?_⟩
  intro A hA2 hsum
  have hlogA_ge : Real.log 2 ≤ Real.log (A.card : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hA2)
  have hlogA_pos : 0 < Real.log (A.card : ℝ) := lt_of_lt_of_le hlog2_pos hlogA_ge
  rcases le_or_gt A.card 4 with hA4 | hA5
  · have hAA_pos : 1 ≤ (A * A).card := by
      obtain ⟨a, ha⟩ := Finset.card_pos.mp (by linarith : 0 < A.card)
      exact Finset.card_pos.mpr ⟨a * a, Finset.mul_mem_mul ha ha⟩
    have hAA_real : (1 : ℝ) ≤ ((A * A).card : ℝ) := by exact_mod_cast hAA_pos
    have hc_le : min (Real.log 2 / 16) (Real.log 2 / (1296 * K ^ 2)) ≤ Real.log 2 / 16 :=
      min_le_left _ _
    have hA_sq : (A.card : ℝ) ^ 2 ≤ 16 := by
      have h4 : (A.card : ℝ) ≤ 4 := by exact_mod_cast hA4
      have h0 : (0 : ℝ) ≤ (A.card : ℝ) := Nat.cast_nonneg _
      nlinarith
    rw [div_le_iff₀ hlogA_pos]
    have h1 : min (Real.log 2 / 16) (Real.log 2 / (1296 * K ^ 2)) * (A.card : ℝ) ^ 2 ≤
        (Real.log 2 / 16) * 16 := by
      have hsq0 : 0 ≤ (A.card : ℝ) ^ 2 := by positivity
      have hc0 : 0 ≤ min (Real.log 2 / 16) (Real.log 2 / (1296 * K ^ 2)) := by positivity
      nlinarith
    nlinarith
  · obtain ⟨P, hPpos, hP2, hPleA, hAle3P, hPP_add, hPP_mul⟩ := exists_pos_part A hA5
    have hsol := solymosi_positive P hPpos hP2
    have hlogP : ((Nat.log 2 P.card : ℝ) + 1) ≤ (2 / Real.log 2) * Real.log (A.card : ℝ) := by
      have h1 := nat_log_add_one_le_real_log hP2
      have h2 : Real.log (P.card : ℝ) ≤ Real.log (A.card : ℝ) :=
        Real.log_le_log (by exact_mod_cast (by linarith : 0 < P.card)) (by exact_mod_cast hPleA)
      have hfac : 0 ≤ 2 / Real.log 2 := by positivity
      nlinarith
    have hP4_low : (A.card : ℝ) ^ 4 / 81 ≤ (P.card : ℝ) ^ 4 := by
      have hAle3P_r : (A.card : ℝ) ≤ 3 * (P.card : ℝ) := by exact_mod_cast hAle3P
      have hA0 : (0 : ℝ) ≤ (A.card : ℝ) := Nat.cast_nonneg _
      have hP0 : (0 : ℝ) ≤ (P.card : ℝ) := Nat.cast_nonneg _
      have h2 : (A.card : ℝ) ^ 2 ≤ 9 * (P.card : ℝ) ^ 2 := by nlinarith
      nlinarith
    have hPP_add_r : ((P + P).card : ℝ) ≤ K * (A.card : ℝ) :=
      le_trans (by exact_mod_cast hPP_add) hsum
    have hPP_mul_r : ((P * P).card : ℝ) ≤ ((A * A).card : ℝ) := by exact_mod_cast hPP_mul
    have hPP_sq : ((P + P).card : ℝ) ^ 2 ≤ K ^ 2 * (A.card : ℝ) ^ 2 := by
      have h0 : (0 : ℝ) ≤ ((P + P).card : ℝ) := Nat.cast_nonneg _
      have hKA0 : 0 ≤ K * (A.card : ℝ) := by positivity
      nlinarith
    have hstep1 : (A.card : ℝ) ^ 4 / 81 ≤
        (16 * K ^ 2 / Real.log 2) * Real.log (A.card : ℝ) * (A.card : ℝ) ^ 2 *
          ((A * A).card : ℝ) := by
      have hlog_nonneg : 0 ≤ (Nat.log 2 P.card : ℝ) + 1 := by positivity
      have hsq_nonneg : 0 ≤ ((P + P).card : ℝ) ^ 2 := by positivity
      have hmul_nonneg : 0 ≤ ((P * P).card : ℝ) := Nat.cast_nonneg _
      have hmulA_nonneg : 0 ≤ ((A * A).card : ℝ) := Nat.cast_nonneg _
      have hKA2_nonneg : 0 ≤ K ^ 2 * (A.card : ℝ) ^ 2 := by positivity
      have h1 : 8 * ((Nat.log 2 P.card : ℝ) + 1) * ((P + P).card : ℝ) ^ 2 * ((P * P).card : ℝ) ≤
          8 * ((2 / Real.log 2) * Real.log (A.card : ℝ)) *
            (K ^ 2 * (A.card : ℝ) ^ 2) * ((A * A).card : ℝ) := by
        have ha : 8 * ((Nat.log 2 P.card : ℝ) + 1) ≤
            8 * ((2 / Real.log 2) * Real.log (A.card : ℝ)) := by linarith
        have hb : 8 * ((Nat.log 2 P.card : ℝ) + 1) * ((P + P).card : ℝ) ^ 2 ≤
            8 * ((2 / Real.log 2) * Real.log (A.card : ℝ)) * (K ^ 2 * (A.card : ℝ) ^ 2) :=
          mul_le_mul ha hPP_sq hsq_nonneg (by positivity)
        exact mul_le_mul hb hPP_mul_r hmul_nonneg (by positivity)
      have heq : 8 * ((2 / Real.log 2) * Real.log (A.card : ℝ)) *
          (K ^ 2 * (A.card : ℝ) ^ 2) * ((A * A).card : ℝ) =
          (16 * K ^ 2 / Real.log 2) * Real.log (A.card : ℝ) * (A.card : ℝ) ^ 2 *
            ((A * A).card : ℝ) := by ring
      linarith
    have hc_le : min (Real.log 2 / 16) (Real.log 2 / (1296 * K ^ 2)) ≤
        Real.log 2 / (1296 * K ^ 2) := min_le_right _ _
    have hA_sq_pos : 0 < (A.card : ℝ) ^ 2 := by
      have : (0 : ℝ) < (A.card : ℝ) := by exact_mod_cast (by linarith : 0 < A.card)
      positivity
    have hmain : (Real.log 2 / (1296 * K ^ 2)) * (A.card : ℝ) ^ 2 / Real.log (A.card : ℝ) ≤
        ((A * A).card : ℝ) := by
      rw [div_le_iff₀ hlogA_pos]
      have hK2_pos : 0 < 1296 * K ^ 2 := by positivity
      have hmul : (A.card : ℝ) ^ 2 * (Real.log 2 / (1296 * K ^ 2)) * (A.card : ℝ) ^ 2 ≤
          (A.card : ℝ) ^ 2 * (((A * A).card : ℝ) * Real.log (A.card : ℝ)) := by
        have hLHS : (A.card : ℝ) ^ 2 * (Real.log 2 / (1296 * K ^ 2)) * (A.card : ℝ) ^ 2 =
            (Real.log 2 / (16 * K ^ 2)) * ((A.card : ℝ) ^ 4 / 81) := by field_simp; ring
        have hRHS : (Real.log 2 / (16 * K ^ 2)) *
            ((16 * K ^ 2 / Real.log 2) * Real.log (A.card : ℝ) * (A.card : ℝ) ^ 2 *
              ((A * A).card : ℝ)) =
            (A.card : ℝ) ^ 2 * (((A * A).card : ℝ) * Real.log (A.card : ℝ)) := by
          field_simp
        rw [hLHS, ← hRHS]
        exact mul_le_mul_of_nonneg_left hstep1 (by positivity)
      have hLHS2 : (A.card : ℝ) ^ 2 * ((Real.log 2 / (1296 * K ^ 2)) * (A.card : ℝ) ^ 2) ≤
          (A.card : ℝ) ^ 2 * (((A * A).card : ℝ) * Real.log (A.card : ℝ)) := by linarith
      exact le_of_mul_le_mul_left hLHS2 hA_sq_pos
    have hstep_c : min (Real.log 2 / 16) (Real.log 2 / (1296 * K ^ 2)) * (A.card : ℝ) ^ 2 /
        Real.log (A.card : ℝ) ≤
        (Real.log 2 / (1296 * K ^ 2)) * (A.card : ℝ) ^ 2 / Real.log (A.card : ℝ) := by
      apply div_le_div_of_nonneg_right _ (le_of_lt hlogA_pos)
      exact mul_le_mul_of_nonneg_right hc_le (le_of_lt hA_sq_pos)
    exact le_trans hstep_c hmain

end Erdos818
