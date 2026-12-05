import Goldbach.Research.MirroredMUR.VoidCofactorRelease

/-! Spatial cuts of the Stage 11 owner ledger at a fixed owner stage.
Both the rough population and the prospective products are cut at the
physical address. The entire debit outside the rough clip is recoverable. -/

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.MirroredMUR

open LegendreClosure.LegendreSingleSquareShellCapstone

abbrev cellVoidMargin (T D owners resolved : Finset ℕ) (wheel : ℕ → ℕ) (S A B : ℕ) : ℤ :=
  prospectiveVoidMargin T owners resolved (fun q => (clippedCofactors D (wheel q) S A B q).card)

theorem clipped_cofactors_filter (D : Finset ℕ) (wheel S A B q : ℕ)
    (side : ℕ → Prop) [DecidablePred side] :
    clippedCofactors (D.filter side) wheel S A B q =
      (clippedCofactors D wheel S A B q).filter (fun r => side (q * r)) := by
  ext r
  simp only [clippedCofactors, Finset.mem_filter]
  tauto

/-- Cut on any physical predicate, including a primorial copy boundary or
a set of phases. This also applies after any chosen owners have fired. -/
theorem cell_void_margin_split (T D owners resolved : Finset ℕ) (wheel : ℕ → ℕ) (S A B : ℕ)
    (side : ℕ → Prop) [DecidablePred side] :
    cellVoidMargin T D owners resolved wheel S A B =
      cellVoidMargin (T.filter side) (D.filter side) owners resolved wheel S A B +
      cellVoidMargin (T.filter (fun n => ¬side n)) (D.filter (fun n => ¬side n))
        owners resolved wheel S A B := by
  have live (p : ℕ → Prop) [DecidablePred p] :
      remainingVoids (T.filter p) resolved = (remainingVoids T resolved).filter p := by
    ext n
    simp only [remainingVoids, Finset.mem_filter]
    tauto
  have supply := (remainingVoids T resolved).card_filter_add_card_filter_not side
  have cap (q : ℕ) :
      (clippedCofactors (D.filter side) (wheel q) S A B q).card +
        (clippedCofactors (D.filter (fun n => ¬side n)) (wheel q) S A B q).card =
        (clippedCofactors D (wheel q) S A B q).card := by
    rw [clipped_cofactors_filter, clipped_cofactors_filter]
    exact Finset.card_filter_add_card_filter_not _
  have split := Finset.sum_congr (s₁ := owners \ resolved) rfl (fun q _ => cap q)
  rw [Finset.sum_add_distrib] at split
  unfold cellVoidMargin prospectiveVoidMargin
  rw [live, live]
  dsimp only
  rw [← supply, ← split, Nat.cast_add, Nat.cast_add, add_sub_add_comm]

/-- Keeping each positive child count gives a floor at least as large as
the one obtained by keeping the positive part of the parent count. -/
theorem positive_part_of_spatial_split (T D owners resolved : Finset ℕ)
    (wheel : ℕ → ℕ) (S A B : ℕ) (side : ℕ → Prop) [DecidablePred side] :
    max 0 (cellVoidMargin T D owners resolved wheel S A B) ≤
      max 0 (cellVoidMargin (T.filter side) (D.filter side) owners resolved wheel S A B) +
      max 0 (cellVoidMargin (T.filter (fun n => ¬side n)) (D.filter (fun n => ¬side n))
        owners resolved wheel S A B) := by
  rw [cell_void_margin_split T D owners resolved wheel S A B side]
  exact max_le (add_nonneg (le_max_left 0 _) (le_max_left 0 _))
    (add_le_add (le_max_right 0 _) (le_max_right 0 _))

/-- On a rough bank, multiplication by the source maps each prospective
quotient back into that owner's physical fiber. Division gives the reverse bound. -/
theorem rough_cofactor_card_eq_owner {ws z S A B w q : ℕ} {T : Finset ℕ}
    (shell : SingleSquareShell S A B) (cube : B < (z+1)^3)
    (rough : T ⊆ bp1RoughSurvivors ws z A B) (source : q ∈ bp2Primes z S)
    (fits : cofactorWheelFits w S B q) :
    (clippedCofactors T w S A B q).card = (bp2OwnerFiberOnSubset T q).card := by
  apply le_antisymm _ (owner_le_clipped_cofactors shell cube rough (Finset.Subset.refl _) source fits)
  apply Finset.card_le_card_of_injOn (q * ·)
  · intro r hr
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hr).2.2.2.1, dvd_mul_right q r⟩
  · intro r _ s _ h
    exact Nat.eq_of_mul_eq_mul_left (Finset.mem_filter.mp source).2.pos h

private theorem pending_owner_unchanged {ws z S A B q : ℕ} {T resolved : Finset ℕ}
    (shell : SingleSquareShell S A B) (cube : B < (z+1)^3)
    (rough : T ⊆ bp1RoughSurvivors ws z A B) (done : resolved ⊆ bp2Primes z S)
    (pending : q ∈ bp2Primes z S \ resolved) :
    bp2OwnerFiberOnSubset (remainingVoids T resolved) q = bp2OwnerFiberOnSubset T q := by
  obtain ⟨source, fresh⟩ := Finset.mem_sdiff.mp pending
  ext n
  constructor
  · intro hn
    obtain ⟨live, hit⟩ := Finset.mem_filter.mp hn
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp live).1, hit⟩
  · intro hn
    obtain ⟨ht, hit⟩ := Finset.mem_filter.mp hn
    have closed : n ∈ bp2ClosedOnSubset T z S := Finset.mem_filter.mpr ⟨ht, q, source, hit⟩
    obtain ⟨_, unique, _⟩ :=
      (subset_bp2_zero_self_overlap_and_exact_owner_witness shell cube rough (A_lh := 1) le_rfl).1 n closed
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨ht, ?_⟩, hit⟩
    intro earlier seen divides
    have eq := (unique earlier (done seen) divides).trans (unique q source hit).symm
    exact fresh (eq ▸ seen)

/-- With products clipped to the rough addresses themselves the margin is
already the exact prime count, at every legal owner stage. -/
theorem rough_clip_margin_exact {ws z S A B : ℕ} {T : Finset ℕ}
    (wheel : ℕ → ℕ) (shell : SingleSquareShell S A B) (cube : B < (z+1)^3)
    (rough : T ⊆ bp1RoughSurvivors ws z A B)
    (fits : ∀ q ∈ bp2Primes z S, cofactorWheelFits (wheel q) S B q)
    (resolved : Finset ℕ) (done : resolved ⊆ bp2Primes z S) :
    cellVoidMargin T T (bp2Primes z S) resolved wheel S A B = ((primesOnSubset T).card : ℤ) := by
  classical
  have exactCap := fun q hq => rough_cofactor_card_eq_owner shell cube rough hq (fits q hq)
  induction resolved using Finset.induction_on with
  | empty =>
    have counts := subset_single_square_shell_exact_partition shell rough
    rw [subset_bp2_card_eq_sum_owner_fibers shell cube rough] at counts
    have total := Finset.sum_congr (s₁ := bp2Primes z S) rfl exactCap
    simp only [cellVoidMargin, prospectiveVoidMargin, remainingVoids, Finset.notMem_empty,
      false_implies, implies_true, Finset.filter_true_of_mem, Finset.sdiff_empty, total]
    rw [counts, Nat.cast_add, add_sub_cancel_right]
  | @insert q rest fresh ih =>
    have prior : rest ⊆ bp2Primes z S := (Finset.subset_insert ..).trans done
    have hq := done (Finset.mem_insert_self q rest)
    have next := Finset.mem_sdiff.mpr ⟨hq, fresh⟩
    have step := void_margin_release T (bp2Primes z S) rest
      (fun p => (clippedCofactors T (wheel p) S A B p).card) next
    change cellVoidMargin T T (bp2Primes z S) (insert q rest) wheel S A B = _ at step
    rw [step, pending_owner_unchanged shell cube rough prior next, exactCap q hq]
    simpa only [add_sub_cancel_right] using ih prior

/-- Every excess debit lies on a specific product address outside the
selected rough bank. A physical address charged by two owners contributes twice. -/
theorem shadow_debits_recover_prime_count {ws z S A B : ℕ} {T D : Finset ℕ}
    (wheel : ℕ → ℕ) (shell : SingleSquareShell S A B) (cube : B < (z+1)^3)
    (rough : T ⊆ bp1RoughSurvivors ws z A B) (clip : T ⊆ D)
    (fits : ∀ q ∈ bp2Primes z S, cofactorWheelFits (wheel q) S B q)
    (resolved : Finset ℕ) (done : resolved ⊆ bp2Primes z S) :
    cellVoidMargin T D (bp2Primes z S) resolved wheel S A B +
      ((∑ q ∈ bp2Primes z S \ resolved, (clippedCofactors (D \ T) (wheel q) S A B q).card : ℕ) : ℤ) =
      ((primesOnSubset T).card : ℤ) := by
  classical
  have split := cell_void_margin_split T D (bp2Primes z S) resolved wheel S A B (· ∈ T)
  have keep : D.filter (· ∈ T) = T := by ext n; simp; exact fun ht => clip ht
  have drop : D.filter (fun n => n ∉ T) = D \ T := by ext n; simp
  rw [keep, drop] at split
  simp only [Finset.filter_mem_eq_inter, Finset.inter_self, Finset.filter_notMem_eq_sdiff,
    Finset.sdiff_self] at split
  rw [rough_clip_margin_exact wheel shell cube rough fits resolved done] at split
  simpa [cellVoidMargin, prospectiveVoidMargin, remainingVoids] using
    congrArg (· + ((∑ q ∈ bp2Primes z S \ resolved,
      (clippedCofactors (D \ T) (wheel q) S A B q).card : ℕ) : ℤ)) split

end ExactFlickerTheorem.Goldbach.Research.MirroredMUR
