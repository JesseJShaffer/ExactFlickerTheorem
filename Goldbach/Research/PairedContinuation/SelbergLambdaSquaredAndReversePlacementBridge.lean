module

public import Goldbach.Research.PairedContinuation.CenteredDivisorPhaseAndGrowingWheelBridge
public import Goldbach.Research.PairedContinuation.AdaptiveTailDepthAndFixedCoreObstructionBridge

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.SelbergLambdaSquaredAndReversePlacementBridge

open scoped BigOperators
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.LegendreHeadAlignedPulseAndPhaseFreeWideBridge
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.LegendreExactSpeciesAndOverlapCreditBridge
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.CenteredDivisorPhaseAndGrowingWheelBridge
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.AdaptiveTailDepthAndFixedCoreObstructionBridge

@[expose] public section

/-!
# `22-M4` — Zero-`gcd` Prime-Subset Selberg `Λ²`, Depth-2 Offset Majorant & Reverse-Placement Bridge
Pure discrete `ℕ / ℤ / ℚ` bridge (`LAW-4` / `LAW-5`): (1) zero-`gcd` Selberg `Λ²` indicator, anchored-core
`s₁ ∪ s₂` bound, Möbius-diagonal quadratic form, `1 / G(F)` completed-square lower bound, exact `d / φ(d)`
optimal weights & single-prime omitted-`φ` gap; (2) Selberg × Depth-2 offset majorant (`21-M4.b2Int`), empty
Class `1b` & `#026` `k ≤ 3` lock; (3) Run 29 reverse-placement bijection (`a > 2*N`), unique source prime
`m ≤ (N+1)/2`, triple/`3/8` zero-residual cutoffs, zero-credit receiver, `N = 394` witness & Pillar-14 bundle.
-/

-- PRIVATE CONSTRUCTIVE HELPERS

private theorem prod_pos_of_primes {s : Finset ℕ} (hs : ∀ p ∈ s, Nat.Prime p) : 0 < ∏ p ∈ s, p :=
  Finset.prod_pos fun p hp => (hs p hp).pos
private theorem prod_dvd_iff_forall_dvd {s : Finset ℕ} (hs : ∀ p ∈ s, Nat.Prime p) (u : ℕ) :
    (∏ p ∈ s, p) ∣ u ↔ ∀ p ∈ s, p ∣ u := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert p s hp ih =>
      have hp_pr := hs p (Finset.mem_insert_self p s)
      have hs_pr : ∀ q ∈ s, Nat.Prime q := fun q hq => hs q (Finset.mem_insert_of_mem hq)
      rw [Finset.prod_insert hp]
      refine ⟨fun hdvd q hq => (Finset.mem_insert.mp hq).elim (fun h => h ▸ dvd_trans (dvd_mul_right _ _) hdvd)
        (fun hqs => (ih hs_pr).mp (dvd_trans (dvd_mul_left _ _) hdvd) q hqs), fun hall =>
        (Nat.Coprime.prod_right fun q hq => (Nat.coprime_primes hp_pr (hs_pr q hq)).mpr fun heq =>
          hp (heq ▸ hq)).mul_dvd_of_dvd_of_dvd (hall p (Finset.mem_insert_self p s))
            ((ih hs_pr).mpr fun q hq => hall q (Finset.mem_insert_of_mem hq))⟩
private theorem prod_union_dvd_iff {s₁ s₂ : Finset ℕ}
    (h1 : ∀ p ∈ s₁, Nat.Prime p) (h2 : ∀ p ∈ s₂, Nat.Prime p) (u : ℕ) :
    (∏ p ∈ s₁ ∪ s₂, p) ∣ u ↔ (∏ p ∈ s₁, p) ∣ u ∧ (∏ p ∈ s₂, p) ∣ u := by
  rw [prod_dvd_iff_forall_dvd (fun p hp => (Finset.mem_union.mp hp).elim (h1 p) (h2 p)),
    prod_dvd_iff_forall_dvd h1, prod_dvd_iff_forall_dvd h2]
  exact ⟨fun h => ⟨fun p hp => h p (Finset.mem_union_left _ hp), fun p hp => h p (Finset.mem_union_right _ hp)⟩,
    fun ⟨hu1, hu2⟩ p hp => (Finset.mem_union.mp hp).elim (hu1 p) (hu2 p)⟩
private theorem coprime_union_indicator_rat (A B : Finset ℕ) (u : ℕ) :
    (if ∀ p ∈ A ∪ B, ¬ p ∣ u then (1 : ℚ) else 0) =
      (if ∀ p ∈ A, ¬ p ∣ u then (1 : ℚ) else 0) * (if ∀ p ∈ B, ¬ p ∣ u then (1 : ℚ) else 0) := by
  have hiff : (∀ p ∈ A ∪ B, ¬ p ∣ u) ↔ (∀ p ∈ A, ¬ p ∣ u) ∧ (∀ p ∈ B, ¬ p ∣ u) :=
    ⟨fun h => ⟨fun p hp => h p (Finset.mem_union_left _ hp), fun p hp => h p (Finset.mem_union_right _ hp)⟩,
     fun ⟨ha, hb⟩ p hp => (Finset.mem_union.mp hp).elim (ha p) (hb p)⟩
  rw [if_congr hiff rfl rfl, ite_and]; split_ifs <;> norm_num
private theorem sieveCoprimeCount_filter_dvd_eq (S_core : Finset ℕ) {d : ℕ} (hd : 0 < d)
    (hcop : ∀ p ∈ S_core, Nat.Coprime p d) (a b : ℕ) :
    ((Finset.Ioc a b).filter (fun u => (∀ p ∈ S_core, ¬ p ∣ u) ∧ d ∣ u)).card =
      sieveCoprimeCount S_core (a / d) (b / d) := by
  unfold sieveCoprimeCount
  refine Finset.card_bij (fun u _ => u / d) (fun u hu => ?_)
    (fun u₁ hu₁ u₂ hu₂ heq => by rw [← Nat.div_mul_cancel (Finset.mem_filter.mp hu₁).2.2, heq,
      Nat.div_mul_cancel (Finset.mem_filter.mp hu₂).2.2]) (fun v hv => ?_)
  · obtain ⟨huIoc, hclr, hdvd⟩ := Finset.mem_filter.mp hu; obtain ⟨hlo, hhi⟩ := Finset.mem_Ioc.mp huIoc
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨(Nat.div_lt_iff_lt_mul hd).mpr
      ((Nat.div_mul_cancel hdvd).symm ▸ hlo), Nat.div_le_div_right hhi⟩,
      fun p hp hpv => hclr p hp (dvd_trans hpv ⟨d, (Nat.div_mul_cancel hdvd).symm⟩)⟩
  · obtain ⟨hvIoc, hclr⟩ := Finset.mem_filter.mp hv; obtain ⟨hlo, hhi⟩ := Finset.mem_Ioc.mp hvIoc
    exact ⟨v * d, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨(Nat.div_lt_iff_lt_mul hd).mp hlo,
      (Nat.le_div_iff_mul_le hd).mp hhi⟩, fun p hp hpvd => hclr p hp ((hcop p hp).dvd_of_dvd_mul_right hpvd),
      dvd_mul_left d v⟩, Nat.mul_div_cancel v hd⟩
private theorem sum_powerset_neg_one_pow_rat (A : Finset ℕ) :
    ∑ t ∈ A.powerset, (-1 : ℚ) ^ t.card = if A = ∅ then 1 else 0 := by
  have h1 := Finset.prod_one_add (s := A) (f := fun _ => (-1 : ℚ))
  rw [← Finset.sum_congr rfl fun t _ => Finset.prod_const (-1 : ℚ), ← h1]; split_ifs with hA
  · rw [hA]; simp
  · obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hA; exact Finset.prod_eq_zero hx (by norm_num)

-- SECTION 1: ZERO-`gcd` PRIME-SUBSET SELBERG `Λ²` & EXACT `d / φ(d)` MINIMIZING WEIGHTS

/-- Pointwise Selberg `Λ²` upper-bound indicator for any finite set `P` and `λ(∅) = 1`. -/
theorem selbergSq_indicator_le (P : Finset ℕ) (lam : Finset ℕ → ℚ) (h0 : lam ∅ = 1) (u : ℕ) :
    (if ∀ p ∈ P, ¬ p ∣ u then (1 : ℚ) else 0) ≤
      (∑ s ∈ P.powerset.filter (fun s => (∏ p ∈ s, p) ∣ u), lam s) ^ 2 := by
  split_ifs with hclr
  · have hf : P.powerset.filter (fun s => (∏ p ∈ s, p) ∣ u) = {∅} := by
      ext s; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton]
      refine ⟨fun ⟨hsP, hdvd⟩ => ?_, fun hs => by subst hs; exact ⟨Finset.empty_subset _, by simp⟩⟩
      by_contra hne; obtain ⟨p, hp⟩ := Finset.nonempty_iff_ne_empty.mpr hne
      exact hclr p (hsP hp) (dvd_trans (Finset.dvd_prod_of_mem (fun x => x) hp) hdvd)
    rw [hf, Finset.sum_singleton, h0]; norm_num
  · exact sq_nonneg _
/-- Zero-`gcd` exact expansion of the squared Selberg sum over `(s₁, s₂)` via `s₁ ∪ s₂`. -/
theorem selbergSq_sum_sq_eq_union (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p) (lam : Finset ℕ → ℚ) (u : ℕ) :
    (∑ s ∈ P.powerset.filter (fun s => (∏ p ∈ s, p) ∣ u), lam s) ^ 2 =
      ∑ s₁ ∈ P.powerset, ∑ s₂ ∈ P.powerset, lam s₁ * lam s₂ * (if (∏ p ∈ s₁ ∪ s₂, p) ∣ u then (1 : ℚ) else 0) := by
  rw [sq, Finset.sum_filter, Finset.sum_mul]; refine Finset.sum_congr rfl fun s₁ hs₁ => ?_; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s₂ hs₂ => ?_
  have hiff := prod_union_dvd_iff (fun p hp => hP p (Finset.mem_powerset.mp hs₁ hp))
    (fun p hp => hP p (Finset.mem_powerset.mp hs₂ hp)) u
  by_cases h1 : (∏ p ∈ s₁, p) ∣ u <;> by_cases h2 : (∏ p ∈ s₂, p) ∣ u <;> simp [h1, h2, hiff]
/-- **Anchored-Core Selberg `Λ²` Single-Sum Upper Bound (`Run 28 B2`):** zero-`gcd` `s₁ ∪ s₂` lift. -/
theorem anchoredCore_selbergSq_singleSum_upper_bound (S_core P_tail : Finset ℕ)
    (hDisj : Disjoint S_core P_tail) (hPr : ∀ p ∈ S_core ∪ P_tail, Nat.Prime p)
    (lam : Finset ℕ → ℚ) (h0 : lam ∅ = 1) (a b : ℕ) :
    (sieveCoprimeCount (S_core ∪ P_tail) a b : ℚ) ≤
      ∑ s₁ ∈ P_tail.powerset, ∑ s₂ ∈ P_tail.powerset, lam s₁ * lam s₂ *
        (sieveCoprimeCount S_core (a / ∏ p ∈ s₁ ∪ s₂, p) (b / ∏ p ∈ s₁ ∪ s₂, p) : ℚ) := by
  have hCore : ∀ p ∈ S_core, Nat.Prime p := fun p hp => hPr p (Finset.mem_union_left _ hp)
  have hTail : ∀ p ∈ P_tail, Nat.Prime p := fun p hp => hPr p (Finset.mem_union_right _ hp)
  calc (sieveCoprimeCount (S_core ∪ P_tail) a b : ℚ)
      = ∑ u ∈ Finset.Ioc a b, (if ∀ p ∈ S_core ∪ P_tail, ¬ p ∣ u then (1 : ℚ) else 0) := by unfold sieveCoprimeCount; rw [Finset.sum_boole]
    _ ≤ ∑ u ∈ Finset.Ioc a b, (if ∀ p ∈ S_core, ¬ p ∣ u then (1 : ℚ) else 0) *
          (∑ s ∈ P_tail.powerset.filter (fun s => (∏ p ∈ s, p) ∣ u), lam s) ^ 2 := Finset.sum_le_sum fun u _ => by
          rw [coprime_union_indicator_rat]
          exact mul_le_mul_of_nonneg_left (selbergSq_indicator_le P_tail lam h0 u) (by split_ifs <;> norm_num)
    _ = ∑ u ∈ Finset.Ioc a b, ∑ s₁ ∈ P_tail.powerset, ∑ s₂ ∈ P_tail.powerset, lam s₁ * lam s₂ *
          (if (∀ p ∈ S_core, ¬ p ∣ u) ∧ (∏ p ∈ s₁ ∪ s₂, p) ∣ u then (1 : ℚ) else 0) := Finset.sum_congr rfl fun u _ => by
          rw [selbergSq_sum_sq_eq_union P_tail hTail lam u, Finset.mul_sum]
          exact Finset.sum_congr rfl fun s₁ _ => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s₂ _ => by split_ifs <;> simp_all
    _ = _ := by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun s₁ hs₁ => ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun s₂ hs₂ => ?_
        have huSub : s₁ ∪ s₂ ⊆ P_tail := Finset.union_subset (Finset.mem_powerset.mp hs₁) (Finset.mem_powerset.mp hs₂)
        have huPr : ∀ p ∈ s₁ ∪ s₂, Nat.Prime p := fun p hp => hTail p (huSub hp)
        have hcop : ∀ p ∈ S_core, Nat.Coprime p (∏ q ∈ s₁ ∪ s₂, q) := fun p hp => Nat.Coprime.prod_right fun q hq =>
          (Nat.coprime_primes (hCore p hp) (huPr q hq)).mpr fun heq => Finset.disjoint_left.mp hDisj hp (heq ▸ huSub hq)
        rw [← Finset.mul_sum, Finset.sum_boole, sieveCoprimeCount_filter_dvd_eq S_core (prod_pos_of_primes huPr) hcop a b]
/-- Rational Euler totient product `φ(s) = ∏_{p ∈ s} (p - 1)` on a finite set `s`. -/
def phiProd (s : Finset ℕ) : ℚ := ∏ p ∈ s, ((p - 1 : ℕ) : ℚ)
/-- Pure prime-subset Selberg `Λ²` quadratic form `∑_{s₁, s₂ ∈ F} λ(s₁) λ(s₂) / ∏ (s₁ ∪ s₂)`. -/
def selbergQuadForm (F : Finset (Finset ℕ)) (lam : Finset ℕ → ℚ) : ℚ :=
  ∑ s₁ ∈ F, ∑ s₂ ∈ F, lam s₁ * lam s₂ / ∏ p ∈ s₁ ∪ s₂, (p : ℚ)
/-- Selberg diagonal denominator `G(F) = ∑_{r ∈ F} 1 / φ(r)`. -/
def selbergG (F : Finset (Finset ℕ)) : ℚ := ∑ r ∈ F, (1 : ℚ) / phiProd r
/-- Optimal Selberg weight exhibiting the exact `d / φ(d)` Euler ratio. -/
def selbergOptWeight (F : Finset (Finset ℕ)) (s : Finset ℕ) : ℚ :=
  (-1 : ℚ) ^ s.card * ((∏ p ∈ s, (p : ℚ)) / phiProd s) / selbergG F *
    ∑ r ∈ F.filter (fun r => s ⊆ r), (1 : ℚ) / phiProd (r \ s)
private theorem phiProd_pos {s : Finset ℕ} (hs : ∀ p ∈ s, 2 ≤ p) : 0 < phiProd s :=
  Finset.prod_pos fun p hp => Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_sub_of_add_le (hs p hp)))
private theorem prod_cast_pos {s : Finset ℕ} (hs : ∀ p ∈ s, 2 ≤ p) : 0 < ∏ p ∈ s, (p : ℚ) :=
  Finset.prod_pos fun p hp => Nat.cast_pos.mpr (lt_of_lt_of_le (by norm_num) (hs p hp))
private theorem selbergG_pos {F : Finset (Finset ℕ)} (h0 : ∅ ∈ F) (hge2 : ∀ s ∈ F, ∀ p ∈ s, 2 ≤ p) : 0 < selbergG F :=
  Finset.sum_pos' (fun r hr => div_nonneg (by norm_num) (le_of_lt (phiProd_pos (hge2 r hr)))) ⟨∅, h0, by simp [phiProd]⟩
private theorem prod_eq_sum_powerset_phiProd {s : Finset ℕ} (hs : ∀ p ∈ s, 2 ≤ p) :
    ∏ p ∈ s, (p : ℚ) = ∑ r ∈ s.powerset, phiProd r := by
  have h1 : ∏ p ∈ s, (p : ℚ) = ∏ p ∈ s, (((p - 1 : ℕ) : ℚ) + (1 : ℚ)) := Finset.prod_congr rfl fun p hp => by
    rw [Nat.cast_sub (le_trans (by norm_num) (hs p hp)), Nat.cast_one]; ring
  rw [h1, Finset.prod_add]; exact Finset.sum_congr rfl fun r _ => by rw [Finset.prod_const_one, mul_one]; rfl
/-- **Exact Möbius-Diagonal Identity for `selbergQuadForm` (`Run 28 B2`):** zero-`gcd` expansion. -/
theorem selbergQuadForm_eq_diagonal (F : Finset (Finset ℕ))
    (hdown : ∀ s ∈ F, ∀ r ⊆ s, r ∈ F) (hge2 : ∀ s ∈ F, ∀ p ∈ s, 2 ≤ p) (lam : Finset ℕ → ℚ) :
    selbergQuadForm F lam =
      ∑ r ∈ F, phiProd r * (∑ d ∈ F.filter (fun d => r ⊆ d), lam d / ∏ p ∈ d, (p : ℚ)) ^ 2 := by
  unfold selbergQuadForm
  have hterm : ∀ s₁ ∈ F, ∀ s₂ ∈ F, lam s₁ * lam s₂ / (∏ p ∈ s₁ ∪ s₂, (p : ℚ)) =
      ∑ r ∈ F, phiProd r * ((if r ⊆ s₁ then lam s₁ / ∏ p ∈ s₁, (p : ℚ) else 0) *
        (if r ⊆ s₂ then lam s₂ / ∏ p ∈ s₂, (p : ℚ) else 0)) := fun s₁ hs₁ s₂ hs₂ => by
    have hP1 := ne_of_gt (prod_cast_pos (hge2 s₁ hs₁)); have hP2 := ne_of_gt (prod_cast_pos (hge2 s₂ hs₂))
    have hPu := ne_of_gt (prod_cast_pos fun p hp => (Finset.mem_union.mp hp).elim (hge2 s₁ hs₁ p) (hge2 s₂ hs₂ p))
    have hfrac : lam s₁ * lam s₂ / (∏ p ∈ s₁ ∪ s₂, (p : ℚ)) =
        (lam s₁ / ∏ p ∈ s₁, (p : ℚ)) * (lam s₂ / ∏ p ∈ s₂, (p : ℚ)) * (∏ p ∈ s₁ ∩ s₂, (p : ℚ)) := by
      field_simp [hP1, hP2, hPu]; linear_combination lam s₁ * lam s₂ * (Finset.prod_union_inter (s₁ := s₁) (s₂ := s₂) (f := fun p => (p : ℚ))).symm
    have hfilt : F.filter (fun r => r ⊆ s₁ ∧ r ⊆ s₂) = (s₁ ∩ s₂).powerset := by
      ext r; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_inter_iff]; exact ⟨fun h => h.2, fun h => ⟨hdown s₁ hs₁ r h.1, h⟩⟩
    rw [hfrac, prod_eq_sum_powerset_phiProd (fun p hp => hge2 s₁ hs₁ p (Finset.mem_inter.mp hp).1), ← hfilt, Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_; by_cases h1 : r ⊆ s₁ <;> by_cases h2 : r ⊆ s₂ <;> simp [h1, h2]; ring
  rw [Finset.sum_congr rfl fun s₁ hs₁ => Finset.sum_congr rfl fun s₂ hs₂ => hterm s₁ hs₁ s₂ hs₂,
    Finset.sum_congr rfl fun _ _ => Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_; rw [sq, Finset.sum_filter, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun s₁ _ => by rw [Finset.mul_sum, Finset.mul_sum]
private theorem selberg_linear_constraint (F : Finset (Finset ℕ))
    (h0 : ∅ ∈ F) (hdown : ∀ s ∈ F, ∀ r ⊆ s, r ∈ F) (lam : Finset ℕ → ℚ) :
    ∑ r ∈ F, (-1 : ℚ) ^ r.card * (∑ d ∈ F.filter (fun d => r ⊆ d), lam d / ∏ p ∈ d, (p : ℚ)) = lam ∅ := by
  have h1 : ∑ r ∈ F, (-1 : ℚ) ^ r.card * (∑ d ∈ F.filter (fun d => r ⊆ d), lam d / ∏ p ∈ d, (p : ℚ)) =
      ∑ d ∈ F, (lam d / ∏ p ∈ d, (p : ℚ)) * ∑ r ∈ F.filter (fun r => r ⊆ d), (-1 : ℚ) ^ r.card := by
    rw [Finset.sum_congr rfl fun r _ => by rw [Finset.sum_filter, Finset.mul_sum], Finset.sum_comm]
    exact Finset.sum_congr rfl fun d _ => by rw [Finset.sum_filter, Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ => by split_ifs <;> ring
  rw [h1, Finset.sum_congr rfl fun d hd => by
    have hf : F.filter (fun r => r ⊆ d) = d.powerset := by
      ext r; simp only [Finset.mem_filter, Finset.mem_powerset]; exact ⟨fun h => h.2, fun h => ⟨hdown d hd r h, h⟩⟩
    rw [hf, sum_powerset_neg_one_pow_rat]]
  exact (Finset.sum_eq_single ∅ (fun _ _ hd0 => by simp [hd0]) (fun h => absurd h0 h)).trans (by simp)
private theorem selbergQuadForm_sub_inv_G_eq (F : Finset (Finset ℕ))
    (h0 : ∅ ∈ F) (hdown : ∀ s ∈ F, ∀ r ⊆ s, r ∈ F) (hge2 : ∀ s ∈ F, ∀ p ∈ s, 2 ≤ p)
    (lam : Finset ℕ → ℚ) (hlam0 : lam ∅ = 1) :
    selbergQuadForm F lam - 1 / selbergG F = ∑ r ∈ F, phiProd r *
      ((∑ d ∈ F.filter (fun d => r ⊆ d), lam d / ∏ p ∈ d, (p : ℚ)) - (-1 : ℚ) ^ r.card / (selbergG F * phiProd r)) ^ 2 := by
  have hG : selbergG F ≠ 0 := ne_of_gt (selbergG_pos h0 hge2)
  have hexp : ∀ r ∈ F, phiProd r * ((∑ d ∈ F.filter (fun d => r ⊆ d), lam d / ∏ p ∈ d, (p : ℚ)) -
          (-1 : ℚ) ^ r.card / (selbergG F * phiProd r)) ^ 2 =
        phiProd r * (∑ d ∈ F.filter (fun d => r ⊆ d), lam d / ∏ p ∈ d, (p : ℚ)) ^ 2 -
        (2 / selbergG F) * ((-1 : ℚ) ^ r.card * (∑ d ∈ F.filter (fun d => r ⊆ d), lam d / ∏ p ∈ d, (p : ℚ))) +
        (1 / selbergG F ^ 2) * (1 / phiProd r) := fun r hr => by
    have hφ := ne_of_gt (phiProd_pos (hge2 r hr))
    have hsgn : ((-1 : ℚ) ^ r.card) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    field_simp [hφ, hG]; linear_combination hsgn
  rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← selbergQuadForm_eq_diagonal F hdown hge2 lam, ← Finset.mul_sum,
    selberg_linear_constraint F h0 hdown lam, hlam0, ← Finset.mul_sum]
  change selbergQuadForm F lam - 1 / selbergG F = selbergQuadForm F lam - 2 / selbergG F * 1 + 1 / selbergG F ^ 2 * selbergG F
  field_simp [hG]; ring
/-- **Selberg `Λ²` Lower Bound (`1 / G(F)`):** exact completed-square inequality for all `λ(∅) = 1`. -/
theorem selbergQuadForm_ge_inv_G (F : Finset (Finset ℕ))
    (h0 : ∅ ∈ F) (hdown : ∀ s ∈ F, ∀ r ⊆ s, r ∈ F) (hge2 : ∀ s ∈ F, ∀ p ∈ s, 2 ≤ p)
    (lam : Finset ℕ → ℚ) (hlam0 : lam ∅ = 1) : 1 / selbergG F ≤ selbergQuadForm F lam :=
  sub_nonneg.mp <| (selbergQuadForm_sub_inv_G_eq F h0 hdown hge2 lam hlam0).symm ▸
    Finset.sum_nonneg fun r hr => mul_nonneg (le_of_lt (phiProd_pos (hge2 r hr))) (sq_nonneg _)
private theorem selbergOptWeight_eq_unfactored {F : Finset (Finset ℕ)}
    (hge2 : ∀ s ∈ F, ∀ p ∈ s, 2 ≤ p) {d : Finset ℕ} (hd : d ∈ F) :
    selbergOptWeight F d = (-1 : ℚ) ^ d.card * (∏ p ∈ d, (p : ℚ)) / selbergG F *
      ∑ u ∈ F.filter (fun u => d ⊆ u), (1 : ℚ) / phiProd u := by
  unfold selbergOptWeight; have hφd := ne_of_gt (phiProd_pos (hge2 d hd))
  have hsum : (1 / phiProd d) * ∑ u ∈ F.filter (fun u => d ⊆ u), (1 : ℚ) / phiProd (u \ d) =
      ∑ u ∈ F.filter (fun u => d ⊆ u), (1 : ℚ) / phiProd u := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u hu => ?_
    have hmul : phiProd d * phiProd (u \ d) = phiProd u := by
      unfold phiProd; rw [← Finset.prod_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.mem_filter.mp hu).2]
    have hφs : phiProd (u \ d) ≠ 0 :=
      ne_of_gt (phiProd_pos fun p hp => hge2 u (Finset.mem_filter.mp hu).1 p (Finset.mem_sdiff.mp hp).1)
    rw [← hmul]; field_simp [hφd, hφs]
  rw [← hsum]; ring
private theorem sum_interval_neg_one_pow {F : Finset (Finset ℕ)}
    (hdown : ∀ s ∈ F, ∀ r ⊆ s, r ∈ F) {r u : Finset ℕ} (hu : u ∈ F) (hru : r ⊆ u) :
    ∑ d ∈ F.filter (fun d => r ⊆ d ∧ d ⊆ u), (-1 : ℚ) ^ d.card = if u = r then (-1 : ℚ) ^ r.card else 0 := by
  have hbij : ∑ d ∈ F.filter (fun d => r ⊆ d ∧ d ⊆ u), (-1 : ℚ) ^ d.card =
      ∑ t ∈ (u \ r).powerset, (-1 : ℚ) ^ r.card * (-1 : ℚ) ^ t.card :=
    Finset.sum_bij (fun d _ => d \ r)
      (fun _ hd => Finset.mem_powerset.mpr (Finset.sdiff_subset_sdiff (Finset.mem_filter.mp hd).2.2 (Finset.Subset.refl r)))
      (fun _ hd₁ _ hd₂ heq => by rw [← Finset.union_sdiff_of_subset (Finset.mem_filter.mp hd₁).2.1, heq,
        Finset.union_sdiff_of_subset (Finset.mem_filter.mp hd₂).2.1])
      (fun t ht => by
        have ht' := Finset.mem_powerset.mp ht; have hsub := Finset.union_subset hru (Finset.Subset.trans ht' Finset.sdiff_subset)
        exact ⟨r ∪ t, Finset.mem_filter.mpr ⟨hdown u hu (r ∪ t) hsub, Finset.subset_union_left, hsub⟩,
          Finset.union_sdiff_cancel_left (Disjoint.mono_right ht' Finset.disjoint_sdiff)⟩)
      (fun d hd => by rw [← pow_add, ← Finset.card_union_of_disjoint Finset.disjoint_sdiff,
        Finset.union_sdiff_of_subset (Finset.mem_filter.mp hd).2.1])
  have hiff : u \ r = ∅ ↔ u = r := by
    rw [Finset.sdiff_eq_empty_iff_subset]; exact ⟨fun hur => Finset.Subset.antisymm hur hru, fun h => h ▸ Finset.Subset.refl r⟩
  rw [hbij, ← Finset.mul_sum, sum_powerset_neg_one_pow_rat]; simp [hiff]
/-- **Optimal Selberg Weights with Exact `d / φ(d)` Euler Ratio (`Run 28 B2 L441`):** `λ*(∅) = 1`, `Q(λ*) = 1/G(F)` minimal. -/
theorem selberg_optimal_weight_with_euler_ratio (F : Finset (Finset ℕ))
    (h0 : ∅ ∈ F) (hdown : ∀ s ∈ F, ∀ r ⊆ s, r ∈ F) (hge2 : ∀ s ∈ F, ∀ p ∈ s, 2 ≤ p) :
    selbergOptWeight F ∅ = 1 ∧ selbergQuadForm F (selbergOptWeight F) = 1 / selbergG F ∧
    (∀ lam : Finset ℕ → ℚ, lam ∅ = 1 → selbergQuadForm F (selbergOptWeight F) ≤ selbergQuadForm F lam) := by
  have hG : selbergG F ≠ 0 := ne_of_gt (selbergG_pos h0 hge2)
  have hopt0 : selbergOptWeight F ∅ = 1 := by
    rw [selbergOptWeight_eq_unfactored hge2 h0, Finset.filter_true_of_mem fun _ _ => Finset.empty_subset _]
    change (-1 : ℚ) ^ 0 * 1 / selbergG F * selbergG F = 1; field_simp [hG]
  have hz : ∀ r ∈ F, ∑ d ∈ F.filter (fun d => r ⊆ d), selbergOptWeight F d / ∏ p ∈ d, (p : ℚ) =
      (-1 : ℚ) ^ r.card / (selbergG F * phiProd r) := fun r hr => by
    have hstep1 : ∑ d ∈ F.filter (fun d => r ⊆ d), selbergOptWeight F d / ∏ p ∈ d, (p : ℚ) =
        (1 / selbergG F) * ∑ d ∈ F.filter (fun d => r ⊆ d), ∑ u ∈ F, (1 / phiProd u) * (if d ⊆ u then (-1 : ℚ) ^ d.card else 0) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d hd => ?_
      have hdF := (Finset.mem_filter.mp hd).1; have hPd := ne_of_gt (prod_cast_pos (hge2 d hdF))
      rw [selbergOptWeight_eq_unfactored hge2 hdF, div_eq_mul_inv, Finset.sum_filter, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_; by_cases hdu : d ⊆ u <;> simp only [hdu, ↓reduceIte, mul_zero, zero_mul]; field_simp [hPd, hG]
    rw [hstep1, Finset.sum_comm, Finset.sum_congr rfl fun u _ => by
      rw [← Finset.mul_sum, ← Finset.sum_filter, Finset.filter_filter], Finset.sum_eq_single r]
    · rw [sum_interval_neg_one_pow hdown hr (Finset.Subset.refl r)]; simp only [↓reduceIte]; ring
    · intro u hu hne; by_cases hru : r ⊆ u
      · rw [sum_interval_neg_one_pow hdown hu hru]; simp [hne]
      · rw [Finset.filter_eq_empty_iff.mpr fun d _ h => hru (Finset.Subset.trans h.1 h.2), Finset.sum_empty, mul_zero]
    · exact fun h => absurd hr h
  have hval : selbergQuadForm F (selbergOptWeight F) = 1 / selbergG F := sub_eq_zero.mp <|
    (selbergQuadForm_sub_inv_G_eq F h0 hdown hge2 (selbergOptWeight F) hopt0).trans <|
      Finset.sum_eq_zero fun r hr => by rw [hz r hr]; ring
  exact ⟨hopt0, hval, fun lam hlam0 => hval ▸ selbergQuadForm_ge_inv_G F h0 hdown hge2 lam hlam0⟩
/-- **Single-Prime Omitted-`φ` Sharpness Gap (`#303` / `Run 28 B2`):** `1 - 1/p` vs. `1 - 1/p + 1/p³`. -/
theorem selberg_single_prime_omitted_phi_gap (p : ℕ) (hp : 2 ≤ p) :
    selbergQuadForm ({∅, {p}} : Finset (Finset ℕ)) (selbergOptWeight {∅, {p}}) = 1 - 1 / (p : ℚ) ∧
    selbergQuadForm ({∅, {p}} : Finset (Finset ℕ))
      (fun s => if s = ∅ then 1 else if s = {p} then -(((p - 1 : ℕ) : ℚ) / (p : ℚ)) else 0) = 1 - 1 / (p : ℚ) + 1 / (p : ℚ) ^ 3 ∧
    selbergQuadForm ({∅, {p}} : Finset (Finset ℕ)) (selbergOptWeight {∅, {p}}) <
      selbergQuadForm ({∅, {p}} : Finset (Finset ℕ))
        (fun s => if s = ∅ then 1 else if s = {p} then -(((p - 1 : ℕ) : ℚ) / (p : ℚ)) else 0) := by
  have hne : (∅ : Finset ℕ) ≠ {p} := (Finset.singleton_ne_empty p).symm
  have hp1 : 1 ≤ p := le_trans (by norm_num) hp; have hp2q : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp
  have hpq : (p : ℚ) ≠ 0 := by linarith
  have hpm1 : ((p : ℚ) - 1) ≠ 0 := by linarith
  have hdown : ∀ s ∈ ({∅, {p}} : Finset (Finset ℕ)), ∀ r ⊆ s, r ∈ ({∅, {p}} : Finset (Finset ℕ)) := fun s hs r hrs => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs ⊢
    exact hs.elim (fun h => Or.inl (Finset.subset_empty.mp (h ▸ hrs))) (fun h => Finset.subset_singleton_iff.mp (h ▸ hrs))
  have hge2 : ∀ s ∈ ({∅, {p}} : Finset (Finset ℕ)), ∀ q ∈ s, 2 ≤ q := fun s hs q hq => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    exact hs.elim (fun h => False.elim (Finset.notMem_empty q (h ▸ hq))) (fun h => Finset.mem_singleton.mp (h ▸ hq) ▸ hp)
  have hopt : selbergQuadForm ({∅, {p}} : Finset (Finset ℕ)) (selbergOptWeight {∅, {p}}) = 1 - 1 / (p : ℚ) := by
    rw [(selberg_optimal_weight_with_euler_ratio _ (by simp) hdown hge2).2.1]
    unfold selbergG; rw [Finset.sum_pair hne]; simp only [phiProd, Finset.prod_empty, Finset.prod_singleton]
    rw [Nat.cast_sub hp1, Nat.cast_one]; field_simp [hpq, hpm1]; ring
  have hbad : selbergQuadForm ({∅, {p}} : Finset (Finset ℕ))
      (fun s => if s = ∅ then 1 else if s = {p} then -(((p - 1 : ℕ) : ℚ) / (p : ℚ)) else 0) = 1 - 1 / (p : ℚ) + 1 / (p : ℚ) ^ 3 := by
    unfold selbergQuadForm; rw [Finset.sum_pair hne, Finset.sum_pair hne, Finset.sum_pair hne]
    simp only [hne.symm, ↓reduceIte, Finset.empty_union, Finset.union_empty, Finset.union_self, Finset.prod_empty, Finset.prod_singleton]
    rw [Nat.cast_sub hp1, Nat.cast_one]; field_simp [hpq]; ring
  exact ⟨hopt, hbad, by linarith [div_pos (show (0 : ℚ) < 1 by norm_num) (pow_pos (show (0 : ℚ) < (p : ℚ) by linarith) 3)]⟩

-- SECTION 2: UNCONDITIONAL DEPTH-2 PRODUCT MAJORANT, EMPTY CLASS `1b` & `#026` 5-SPECIES RSC LOCK

/-- Exact values of `21-M4.b2Int` at `k = 3` and `k = 4`: `b₂(3) = 1`, `b₂(4) = 3`. -/
theorem b2Int_three_four : b2Int 3 = 1 ∧ b2Int 4 = 3 := by simp [b2Int, Nat.choose]
/-- **Unconditional Selberg `Λ²` × Depth-2 Offset Pointwise Majorant (`Run 28 B2 / Run 29 B2`):** reuses `21-M4.b2Int`. -/
theorem selberg_times_depth2_offset_pointwise_majorant (S_core P_tail P_mid : Finset ℕ)
    (lam : Finset ℕ → ℚ) (h0 : lam ∅ = 1) (u : ℕ) :
    (if ∀ p ∈ S_core ∪ P_tail ∪ P_mid, ¬ p ∣ u then (1 : ℚ) else 0) ≤
      (if ∀ p ∈ S_core, ¬ p ∣ u then (1 : ℚ) else 0) *
        (∑ s ∈ P_tail.powerset.filter (fun s => (∏ p ∈ s, p) ∣ u), lam s) ^ 2 *
        (b2Int (P_mid.filter (fun p => p ∣ u)).card : ℚ) := by
  have hb2nn : (0 : ℚ) ≤ (b2Int (P_mid.filter (fun p => p ∣ u)).card : ℚ) := by exact_mod_cast b2Int_nonneg _
  split_ifs with hall hC
  · have hT : ∀ p ∈ P_tail, ¬ p ∣ u := fun p hp => hall p (Finset.mem_union_left _ (Finset.mem_union_right _ hp))
    have hM : (P_mid.filter (fun p => p ∣ u)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; exact fun p hp => hall p (Finset.mem_union_right _ hp)
    have hsel := selbergSq_indicator_le P_tail lam h0 u; split_ifs at hsel
    rw [hM, b2Int_zero_one_two.1, Int.cast_one, one_mul, mul_one]; exact hsel
  · exact absurd (fun p hp => hall p (Finset.mem_union_left _ (Finset.mem_union_left _ hp))) hC
  · exact mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) hb2nn
  · simp
/-- **Empty Semiprime Offset Class `1b` (`Run 28 B2 L543`):** `q ≤ N`, `N² < q * (p * r)`, `p ≤ ⌊√N⌋` force `⌊√N⌋ < r`. -/
theorem semiprime_offset_class1b_empty {N q u p r : ℕ}
    (hq : q ≤ N) (hlo : N ^ 2 < q * u) (hu : u = p * r) (hp : p ≤ Nat.sqrt N) : Nat.sqrt N < r := by
  by_contra hle
  exact not_lt_of_ge (by rw [sq]; exact Nat.mul_le_mul hq (hu ▸ le_trans (Nat.mul_le_mul hp (Nat.le_of_not_lt hle)) (Nat.sqrt_le N))) hlo
/-- **Exact `#026` 5-Species Depth-2 Offset Residual Isolation (`Run 29 B2`):** `k ≤ 3` isolates pure triples `k = 3`. -/
theorem depth2_offset_exact_residual_three_eighths_eq_P3 (P_mid : Finset ℕ) (u : ℕ)
    (hle : (P_mid.filter (fun p => p ∣ u)).card ≤ 3) :
    b2Int (P_mid.filter (fun p => p ∣ u)).card - (if (P_mid.filter (fun p => p ∣ u)).card = 0 then (1 : ℤ) else 0) =
      if (P_mid.filter (fun p => p ∣ u)).card = 3 then (1 : ℤ) else 0 := by
  generalize (P_mid.filter (fun p => p ∣ u)).card = k at hle ⊢
  rcases k with _ | _ | _ | _ | k
  · simp [b2Int_zero_one_two.1]
  · simp [b2Int_zero_one_two.2.1]
  · simp [b2Int_zero_one_two.2.2]
  · simp [b2Int_three_four.1]
  · linarith

-- SECTION 3: RUN 29 ALL-INDEX REVERSE-PLACEMENT BIJECTION & ZERO-CREDIT RECEIVER

/-- **Unique Shell Address for `a > 2 * N` (`Run 29 B1 L227`):** at most one multiple lands in `(N², N² + 2 * N]`. -/
theorem triple_unique_shell_address_of_gt_two_mul_N {N a m₁ m₂ : ℕ} (ha : 2 * N < a)
    (h1 : a * m₁ ∈ Finset.Ioc (N ^ 2) (N ^ 2 + 2 * N)) (h2 : a * m₂ ∈ Finset.Ioc (N ^ 2) (N ^ 2 + 2 * N)) :
    m₁ = m₂ ∧ m₁ = (N ^ 2 + 2 * N) / a := by
  have hpos : 0 < a := lt_of_le_of_lt (Nat.zero_le _) ha
  have huniq : ∀ m, a * m ∈ Finset.Ioc (N ^ 2) (N ^ 2 + 2 * N) → m = (N ^ 2 + 2 * N) / a := fun m hm => by
    obtain ⟨hlo, hhi⟩ := Finset.mem_Ioc.mp hm
    exact le_antisymm ((Nat.le_div_iff_mul_le hpos).mpr (by simpa [mul_comm] using hhi))
      (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hpos).mpr (by nlinarith)))
  have hm1 := huniq m₁ h1; exact ⟨hm1.trans (huniq m₂ h2).symm, hm1⟩
/-- **Exact Remainder Criterion for Shell Landing (`Run 29 B1`):** `a * ⌊U/a⌋ ∈ (N², U]` iff `U % a < 2 * N`. -/
theorem triple_shell_hit_iff_mod_lt {N a : ℕ} (hN : 0 < N) (ha : 2 * N < a) :
    a * ((N ^ 2 + 2 * N) / a) ∈ Finset.Ioc (N ^ 2) (N ^ 2 + 2 * N) ↔ (N ^ 2 + 2 * N) % a < 2 * N := by
  have _ := hN; have _ := ha
  have hdiv : a * ((N ^ 2 + 2 * N) / a) + (N ^ 2 + 2 * N) % a = N ^ 2 + 2 * N := Nat.div_add_mod _ a
  rw [Finset.mem_Ioc]; exact ⟨fun ⟨hlo, _⟩ => by linarith, fun hlt => ⟨by linarith, Nat.mul_div_le _ _⟩⟩
/-- **Reverse-Placement Unique Source Prime (`Run 29 B1 L227–L235`):** unique prime divisor `> ⌊√N⌋` with `m ≤ (N+1)/2`. -/
theorem reverse_placement_unique_source_prime {N a p₁ p₂ p₃ m : ℕ}
    (ha : 2 * N < a) (hmem : a * m ∈ Finset.Ioc (N ^ 2) (N ^ 2 + 2 * N)) (ha_eq : a = p₁ * p₂ * p₃)
    (hp1 : p₁ ≤ Nat.sqrt N) (hp2 : p₂ ≤ Nat.sqrt N) (hp3 : p₃ ≤ Nat.sqrt N)
    (hm : Nat.Prime m) (hm_gt : Nat.sqrt N < m) :
    (∀ q : ℕ, Nat.Prime q → Nat.sqrt N < q → (q ∣ a * m ↔ q = m)) ∧
    m ≤ (N + 1) / 2 ∧ m ∈ (Finset.Ioc (Nat.sqrt N) N).filter Nat.Prime := by
  have ha0 : 0 < a := lt_of_le_of_lt (Nat.zero_le _) ha
  have hp1_pos : 0 < p₁ := Nat.pos_of_ne_zero fun h => by rw [h, zero_mul, zero_mul] at ha_eq; linarith
  have hp2_pos : 0 < p₂ := Nat.pos_of_ne_zero fun h => by rw [h, mul_zero, zero_mul] at ha_eq; linarith
  have hp3_pos : 0 < p₃ := Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at ha_eq; linarith
  have huniq : ∀ q : ℕ, Nat.Prime q → Nat.sqrt N < q → (q ∣ a * m ↔ q = m) := fun q hq hq_gt => by
    refine ⟨fun hdvd => ?_, fun hqm => hqm ▸ dvd_mul_left m a⟩; rw [ha_eq] at hdvd
    have hnot : ∀ {x : ℕ}, 0 < x → x ≤ Nat.sqrt N → ¬ q ∣ x := fun hx0 hxs hqx => not_lt_of_ge (le_trans (Nat.le_of_dvd hx0 hqx) hxs) hq_gt
    exact (hq.dvd_mul.mp hdvd).elim (fun h123 => (hq.dvd_mul.mp h123).elim (fun h12 => (hq.dvd_mul.mp h12).elim
      (fun h1 => False.elim (hnot hp1_pos hp1 h1)) (fun h2 => False.elim (hnot hp2_pos hp2 h2)))
      (fun h3 => False.elim (hnot hp3_pos hp3 h3))) (Nat.prime_dvd_prime_iff_eq hq hm).mp
  have hm_half : m ≤ (N + 1) / 2 := by
    obtain ⟨_, hhi⟩ := Finset.mem_Ioc.mp hmem; by_contra hgt
    have hdm := Nat.div_add_mod (N + 1) 2; have hmod : (N + 1) % 2 ≤ 1 := Nat.le_of_lt_succ (Nat.mod_lt _ (by norm_num))
    have h2m : N + 2 ≤ 2 * m := by linarith [Nat.succ_le_of_lt (Nat.lt_of_not_ge hgt)]
    nlinarith
  have hm_le_N : m ≤ N := by linarith [hm.two_le, le_trans (Nat.mul_le_mul_left 2 hm_half) (Nat.mul_div_le (N + 1) 2)]
  exact ⟨huniq, hm_half, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hm_gt, hm_le_N⟩, hm⟩⟩
/-- **Triple-Cutoff Zero-Residual Law (`Run 29 B1`):** `q > ((N + 1)² - 1) / (p₁p₂p₃)` clears all `a ≥ p₁p₂p₃`. -/
theorem source_above_triple_cutoff_zero_residual {N a p₁ p₂ p₃ q : ℕ}
    (hp : 0 < p₁ * p₂ * p₃) (hle : p₁ * p₂ * p₃ ≤ a) (hq : ((N + 1) ^ 2 - 1) / (p₁ * p₂ * p₃) < q) :
    (N + 1) ^ 2 - 1 < q * a := lt_of_lt_of_le ((Nat.div_lt_iff_lt_mul hp).mp hq) (Nat.mul_le_mul_left q hle)
/-- **Uncapped `3/8` ↔ `7/8` Zero-Residual Corollary (`Run 29 B1`):** `(N + 1)⁹ < a⁸`, `(N + 1)⁷ ≤ q⁸` force `(N + 1)² - 1 < q * a`. -/
theorem source_above_three_eighths_seven_eighths_zero_residual {N a q : ℕ}
    (hN : 0 < N) (ha : (N + 1) ^ 9 < a ^ 8) (hq : (N + 1) ^ 7 ≤ q ^ 8) : (N + 1) ^ 2 - 1 < q * a := by
  have _ := hN; have hq8_pos : 0 < q ^ 8 := lt_of_lt_of_le (pow_pos (Nat.succ_pos N) 7) hq
  have h16 : ((N + 1) ^ 2) ^ 8 < (q * a) ^ 8 := by
    calc ((N + 1) ^ 2) ^ 8 = (N + 1) ^ 7 * (N + 1) ^ 9 := by ring
      _ < q ^ 8 * a ^ 8 := lt_of_le_of_lt (Nat.mul_le_mul_right _ hq) (Nat.mul_lt_mul_of_pos_left ha hq8_pos)
      _ = (q * a) ^ 8 := by ring
  exact lt_of_le_of_lt (Nat.sub_le _ 1) (by by_contra hle; exact not_lt_of_ge (Nat.pow_le_pow_left (Nat.le_of_not_lt hle) 8) h16)
/-- **Zero-Credit Triple-Residual Legendre Prime-Existence Receiver (`Run 29 B1`):** specializes `21-M2` at `C_lo = 0`. -/
theorem legendre_zeroCredit_tripleResidual_prime_exists {N D_true Q_res T : ℕ} (hN : 1 ≤ N)
    (hD : headAlignedDebit N (Nat.sqrt N) (Nat.sqrt N) ≤ D_true + Q_res)
    (hT : T ≤ (headSurvivors N (Nat.sqrt N)).card) (hmargin : D_true + Q_res < T) : ∃ p ∈ shellIoc N, Nat.Prime p :=
  legendre_zeroNarrow_credited_prime_exists (C_lo := 0) hN hD (Nat.zero_le _) (by simpa using lt_of_lt_of_le hmargin hT)
/-- **Constructive Nonzero Pure-Middle-Triple Residual Witness (`#307` / `Run 29 L235`):** `{13,17,19}·37 = 394² + 127`. -/
theorem nonzero_triple_residual_witness_394 : 394 ^ 2 < 13 * 17 * 19 * 37 ∧ 13 * 17 * 19 * 37 < 395 ^ 2 :=
  ⟨Nat.lt_add_of_pos_right (k := 127) (Nat.succ_pos 126), Nat.lt_add_of_pos_right (k := 662) (Nat.succ_pos 661)⟩

-- SECTION 4: COMPACT PILLAR-14 EXPORT BUNDLE (`def`, NOT `abbrev`)

/-- Compact Pillar-14 export bundle (`def` to keep Capstone `.olean` `< 225 KB`) for `22-M4`. -/
def Pillar14SelbergAndReversePlacementBundle : Prop :=
  (∀ (P : Finset ℕ) (lam : Finset ℕ → ℚ), lam ∅ = 1 → ∀ u : ℕ, (if ∀ p ∈ P, ¬ p ∣ u then (1 : ℚ) else 0) ≤ (∑ s ∈ P.powerset.filter (fun s => (∏ p ∈ s, p) ∣ u), lam s) ^ 2) ∧
  (∀ (S_core P_tail : Finset ℕ), Disjoint S_core P_tail → (∀ p ∈ S_core ∪ P_tail, Nat.Prime p) → ∀ (lam : Finset ℕ → ℚ), lam ∅ = 1 → ∀ a b : ℕ,
      (sieveCoprimeCount (S_core ∪ P_tail) a b : ℚ) ≤ ∑ s₁ ∈ P_tail.powerset, ∑ s₂ ∈ P_tail.powerset, lam s₁ * lam s₂ * (sieveCoprimeCount S_core (a / ∏ p ∈ s₁ ∪ s₂, p) (b / ∏ p ∈ s₁ ∪ s₂, p) : ℚ)) ∧
  (∀ (F : Finset (Finset ℕ)), ∅ ∈ F → (∀ s ∈ F, ∀ r ⊆ s, r ∈ F) → (∀ s ∈ F, ∀ p ∈ s, 2 ≤ p) →
      selbergOptWeight F ∅ = 1 ∧ selbergQuadForm F (selbergOptWeight F) = 1 / selbergG F ∧ (∀ lam : Finset ℕ → ℚ, lam ∅ = 1 → selbergQuadForm F (selbergOptWeight F) ≤ selbergQuadForm F lam)) ∧
  (∀ (p : ℕ), 2 ≤ p → selbergQuadForm ({∅, {p}} : Finset (Finset ℕ)) (selbergOptWeight {∅, {p}}) <
      selbergQuadForm ({∅, {p}} : Finset (Finset ℕ)) (fun s => if s = ∅ then 1 else if s = {p} then -(((p - 1 : ℕ) : ℚ) / (p : ℚ)) else 0)) ∧
  (∀ (S_core P_tail P_mid : Finset ℕ) (lam : Finset ℕ → ℚ), lam ∅ = 1 → ∀ u : ℕ,
      (if ∀ p ∈ S_core ∪ P_tail ∪ P_mid, ¬ p ∣ u then (1 : ℚ) else 0) ≤ (if ∀ p ∈ S_core, ¬ p ∣ u then (1 : ℚ) else 0) *
        (∑ s ∈ P_tail.powerset.filter (fun s => (∏ p ∈ s, p) ∣ u), lam s) ^ 2 * (b2Int (P_mid.filter (fun p => p ∣ u)).card : ℚ)) ∧
  (∀ {N q u p r : ℕ}, q ≤ N → N ^ 2 < q * u → u = p * r → p ≤ Nat.sqrt N → Nat.sqrt N < r) ∧
  (∀ (P_mid : Finset ℕ) (u : ℕ), (P_mid.filter (fun p => p ∣ u)).card ≤ 3 →
      b2Int (P_mid.filter (fun p => p ∣ u)).card - (if (P_mid.filter (fun p => p ∣ u)).card = 0 then (1 : ℤ) else 0) = if (P_mid.filter (fun p => p ∣ u)).card = 3 then (1 : ℤ) else 0) ∧
  (∀ {N a m₁ m₂ : ℕ}, 2 * N < a → a * m₁ ∈ Finset.Ioc (N ^ 2) (N ^ 2 + 2 * N) → a * m₂ ∈ Finset.Ioc (N ^ 2) (N ^ 2 + 2 * N) → m₁ = m₂ ∧ m₁ = (N ^ 2 + 2 * N) / a) ∧
  (∀ {N a p₁ p₂ p₃ m : ℕ}, 2 * N < a → a * m ∈ Finset.Ioc (N ^ 2) (N ^ 2 + 2 * N) → a = p₁ * p₂ * p₃ → p₁ ≤ Nat.sqrt N → p₂ ≤ Nat.sqrt N → p₃ ≤ Nat.sqrt N → Nat.Prime m → Nat.sqrt N < m →
      (∀ q : ℕ, Nat.Prime q → Nat.sqrt N < q → (q ∣ a * m ↔ q = m)) ∧ m ≤ (N + 1) / 2 ∧ m ∈ (Finset.Ioc (Nat.sqrt N) N).filter Nat.Prime) ∧
  (∀ {N a q : ℕ}, 0 < N → (N + 1) ^ 9 < a ^ 8 → (N + 1) ^ 7 ≤ q ^ 8 → (N + 1) ^ 2 - 1 < q * a) ∧
  (∀ {N D_true Q_res T : ℕ}, 1 ≤ N → headAlignedDebit N (Nat.sqrt N) (Nat.sqrt N) ≤ D_true + Q_res → T ≤ (headSurvivors N (Nat.sqrt N)).card → D_true + Q_res < T → ∃ p ∈ shellIoc N, Nat.Prime p) ∧
  (394 ^ 2 < 13 * 17 * 19 * 37 ∧ 13 * 17 * 19 * 37 < 395 ^ 2)
/-- Unconditional proof of `Pillar14SelbergAndReversePlacementBundle`. -/
theorem pillar14SelbergAndReversePlacementBundle_holds : Pillar14SelbergAndReversePlacementBundle :=
  ⟨selbergSq_indicator_le, anchoredCore_selbergSq_singleSum_upper_bound, selberg_optimal_weight_with_euler_ratio,
   fun p hp => (selberg_single_prime_omitted_phi_gap p hp).2.2, selberg_times_depth2_offset_pointwise_majorant,
   semiprime_offset_class1b_empty, depth2_offset_exact_residual_three_eighths_eq_P3,
   triple_unique_shell_address_of_gt_two_mul_N, reverse_placement_unique_source_prime,
   source_above_three_eighths_seven_eighths_zero_residual, legendre_zeroCredit_tripleResidual_prime_exists,
   nonzero_triple_residual_witness_394⟩

end

end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.SelbergLambdaSquaredAndReversePlacementBridge
