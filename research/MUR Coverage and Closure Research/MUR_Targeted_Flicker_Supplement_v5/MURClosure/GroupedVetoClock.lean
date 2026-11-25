import MURClosure.VetoOwnerLedger
import MURClosure.ShortCreditPairClock

/-!
# Exact grouped-veto clocks on physical credit windows

Only actual earlier veto sources enter the chosen wheel. Removing that
block jointly is an exact coprimality mask. Raw rows, remaining vetoes,
and pair intersections retain their physical start and square-clipped
length at the resulting least-common period.
-/

set_option autoImplicit false

namespace FiveUP.MUR.ReciprocalCofactor

open scoped BigOperators
open ExactFlickerTheorem.PrimePulseGenerator.FactorialPrimorialGeneratorSource
  (mem_derivedGeneratorFinset_iff_prime)

/-- The selected wheel contains only actual earlier veto primes. -/
def shortBlockWheel (E p ell : ℕ) (B : Finset ℕ) : ℕ :=
  ∏ t ∈ shortBlockSources E p ell B, t

/-- Canonical unit residues for a finite positive wheel. -/
def shortWheelUnitPattern (W : ℕ) : Finset ℕ :=
  (Finset.range W).filter (fun r => r.Coprime W)

/-- Raw collision and reflected phase, jointly cleared of the selected wheel. -/
def shortBlockRawPattern (E p ell : ℕ) (B : Finset ℕ) : Finset ℕ :=
  jointResiduePattern (Nat.lcm 12 ell) (shortCreditRawPattern E p ell)
    (shortBlockWheel E p ell B) (shortWheelUnitPattern (shortBlockWheel E p ell B))

/-- One remaining veto adds its zero residue to the grouped raw pattern. -/
def shortBlockVetoPattern (E p ell : ℕ) (B : Finset ℕ) (t : ℕ) : Finset ℕ :=
  jointResiduePattern (Nat.lcm (Nat.lcm 12 ell) (shortBlockWheel E p ell B))
    (shortBlockRawPattern E p ell B) t {0}

/-- Pair intersections clear the union of both actual selected source sets;
shared primes appear once, even when the two chosen blocks differ. -/
def shortBlockPairWheel (E p ell t : ℕ) (B C : Finset ℕ) : ℕ :=
  ∏ u ∈ shortBlockSources E p ell B ∪ shortBlockSources E p t C, u

/-- Both raw reflected phases and the combined grouped coprimality mask. -/
def shortBlockPairPattern (E p ell t : ℕ) (B C : Finset ℕ) : Finset ℕ :=
  jointResiduePattern (Nat.lcm (Nat.lcm 12 ell) t) (shortCreditPairPattern E p ell t)
    (shortBlockPairWheel E p ell t B C)
    (shortWheelUnitPattern (shortBlockPairWheel E p ell t B C))

private theorem prime_of_mem_shortBlockSources (E p ell : ℕ) (B : Finset ℕ)
    {t : ℕ} (ht : t ∈ shortBlockSources E p ell B) : t.Prime :=
  (mem_derivedGeneratorFinset_iff_prime.mp
    (Finset.mem_filter.mp (Finset.mem_inter.mp ht).1).1).2

private theorem avoids_prime_set_iff_coprime (S : Finset ℕ)
    (hS : ∀ t ∈ S, t.Prime) (k : ℕ) :
    (∀ t ∈ S, ¬ t ∣ k) ↔ k.Coprime (∏ t ∈ S, t) := by
  rw [Nat.coprime_prod_right_iff]
  constructor
  · intro h t ht
    exact ((hS t ht).coprime_iff_not_dvd.mpr (h t ht)).symm
  · intro h t ht
    exact (hS t ht).coprime_iff_not_dvd.mp (h t ht).symm

/-- The empty chosen wheel is one; every other factor is a positive prime. -/
theorem shortBlockWheel_pos (E p ell : ℕ) (B : Finset ℕ) :
    0 < shortBlockWheel E p ell B := by
  exact Finset.prod_pos (fun t ht => (prime_of_mem_shortBlockSources E p ell B ht).pos)

/-- Jointly avoiding the selected prime vetoes is exactly wheel coprimality. -/
theorem shortBlock_avoids_iff_coprime (E p ell k : ℕ) (B : Finset ℕ) :
    (∀ t ∈ shortBlockSources E p ell B, ¬ t ∣ k) ↔
      k.Coprime (shortBlockWheel E p ell B) := by
  exact avoids_prime_set_iff_coprime _
    (fun _ ht => prime_of_mem_shortBlockSources E p ell B ht) k

private theorem mem_shortWheelUnitPattern (W k : ℕ) (hW : 0 < W) :
    k % W ∈ shortWheelUnitPattern W ↔ k.Coprime W := by
  simp only [shortWheelUnitPattern, Finset.mem_filter, Finset.mem_range,
    Nat.mod_lt k hW, true_and]
  simpa only [Nat.coprime_comm] using Iff.of_eq ((Nat.periodic_coprime W).map_mod_nat k)

/-- Grouped raw addresses are one exact residue window at the chosen
wheel's joint period, with the unchanged physical start and proper clip. -/
theorem shortBlockRaw_eq_residueWindow (E L U : ℕ) {p ell : ℕ} (B : Finset ℕ)
    (hp : p.Prime) (hell : ell.Prime) (hne : p ≠ ell) (hactive : ell * ell ≤ E) :
    shortBlockRaw E L U p ell B =
      residueWindow (Nat.lcm (Nat.lcm 12 ell) (shortBlockWheel E p ell B))
        (shortBlockRawPattern E p ell B)
        (lowerCofactor L p) (properCreditClipLength E L U p ell) := by
  rw [shortBlockRaw, shortCreditRaw_eq_residueWindow E L U hp hell hne hactive,
    shortBlockRawPattern,
    ← residueWindow_intersection (Nat.lcm_pos (by norm_num : 0 < (12 : ℕ)) hell.pos)
      (shortBlockWheel_pos E p ell B)]
  ext k
  simp only [Finset.mem_filter, Finset.mem_inter, mem_residueWindow,
    shortBlock_avoids_iff_coprime E p ell k B,
    mem_shortWheelUnitPattern _ k (shortBlockWheel_pos E p ell B)]
  tauto

/-- A positive remaining veto has its own exact small joint clock; overlap
with the chosen wheel is retained rather than assumed independent. -/
theorem shortBlockVeto_eq_residueWindow (E L U : ℕ) {p ell t : ℕ} (B : Finset ℕ)
    (hp : p.Prime) (hell : ell.Prime) (hne : p ≠ ell) (hactive : ell * ell ≤ E)
    (ht : 0 < t) :
    shortBlockVeto E L U p ell B t =
      residueWindow
        (Nat.lcm (Nat.lcm (Nat.lcm 12 ell) (shortBlockWheel E p ell B)) t)
        (shortBlockVetoPattern E p ell B t)
        (lowerCofactor L p) (properCreditClipLength E L U p ell) := by
  rw [shortBlockVeto, shortBlockRaw_eq_residueWindow E L U B hp hell hne hactive,
    shortBlockVetoPattern,
    ← residueWindow_intersection
      (Nat.lcm_pos (Nat.lcm_pos (by norm_num : 0 < (12 : ℕ)) hell.pos)
        (shortBlockWheel_pos E p ell B)) ht]
  ext k
  simp only [Finset.mem_filter, Finset.mem_inter, mem_residueWindow,
    Finset.mem_singleton, Nat.dvd_iff_mod_eq_zero]
  tauto

/-- Exact grouped raw mass is complete periods plus the original-phase tail. -/
theorem shortBlockRaw_card_exact_periods (E L U : ℕ) {p ell : ℕ} (B : Finset ℕ)
    (hp : p.Prime) (hell : ell.Prime) (hne : p ≠ ell) (hactive : ell * ell ≤ E) :
    let D := Nat.lcm (Nat.lcm 12 ell) (shortBlockWheel E p ell B)
    let R := shortBlockRawPattern E p ell B
    let n := properCreditClipLength E L U p ell
    (shortBlockRaw E L U p ell B).card =
      (n / D) * R.card + (residueWindow D R (lowerCofactor L p) (n % D)).card := by
  dsimp only
  rw [shortBlockRaw_eq_residueWindow E L U B hp hell hne hactive]
  exact card_residueWindow_quotient_remainder _ _ (Finset.filter_subset _ _) _ _

/-- Exact remaining-veto mass keeps the same clip and its complete residual tail. -/
theorem shortBlockVeto_card_exact_periods (E L U : ℕ) {p ell t : ℕ} (B : Finset ℕ)
    (hp : p.Prime) (hell : ell.Prime) (hne : p ≠ ell) (hactive : ell * ell ≤ E)
    (ht : 0 < t) :
    let D := Nat.lcm (Nat.lcm (Nat.lcm 12 ell) (shortBlockWheel E p ell B)) t
    let R := shortBlockVetoPattern E p ell B t
    let n := properCreditClipLength E L U p ell
    (shortBlockVeto E L U p ell B t).card =
      (n / D) * R.card + (residueWindow D R (lowerCofactor L p) (n % D)).card := by
  dsimp only
  rw [shortBlockVeto_eq_residueWindow E L U B hp hell hne hactive ht]
  exact card_residueWindow_quotient_remainder _ _ (Finset.filter_subset _ _) _ _

/-- Every term of the grouped lower bound has an exact residue-window count
on the original short physical interval. -/
theorem shortBlockLowerBound_eq_small_windows (E L U : ℕ) {p ell : ℕ} (B : Finset ℕ)
    (hp : p.Prime) (hell : ell.Prime) (hne : p ≠ ell) (hactive : ell * ell ≤ E) :
    let a := lowerCofactor L p
    let n := properCreditClipLength E L U p ell
    let D := Nat.lcm (Nat.lcm 12 ell) (shortBlockWheel E p ell B)
    shortBlockLowerBound E L U p ell B =
      (residueWindow D (shortBlockRawPattern E p ell B) a n).card -
        ∑ t ∈ shortCreditVetoSources E p ell \ B,
          (residueWindow (Nat.lcm D t) (shortBlockVetoPattern E p ell B t) a n).card := by
  dsimp only
  unfold shortBlockLowerBound
  rw [shortBlockRaw_eq_residueWindow E L U B hp hell hne hactive]
  congr 1
  apply Finset.sum_congr rfl
  intro t ht
  have htprime := (mem_derivedGeneratorFinset_iff_prime.mp
    (Finset.mem_filter.mp (Finset.mem_sdiff.mp ht).1).1).2
  rw [shortBlockVeto_eq_residueWindow E L U B hp hell hne hactive htprime.pos]

private theorem prime_of_mem_block_pair_sources (E p ell t : ℕ) (B C : Finset ℕ)
    {u : ℕ} (hu : u ∈ shortBlockSources E p ell B ∪ shortBlockSources E p t C) :
    u.Prime := by
  rcases Finset.mem_union.mp hu with h | h
  · exact prime_of_mem_shortBlockSources E p ell B h
  · exact prime_of_mem_shortBlockSources E p t C h

/-- The combined pair wheel is positive, including empty chosen blocks. -/
theorem shortBlockPairWheel_pos (E p ell t : ℕ) (B C : Finset ℕ) :
    0 < shortBlockPairWheel E p ell t B C := by
  exact Finset.prod_pos (fun u hu => (prime_of_mem_block_pair_sources E p ell t B C hu).pos)

private theorem block_pair_avoids_iff_coprime (E p ell t k : ℕ) (B C : Finset ℕ) :
    ((∀ u ∈ shortBlockSources E p ell B, ¬ u ∣ k) ∧
      ∀ u ∈ shortBlockSources E p t C, ¬ u ∣ k) ↔
        k.Coprime (shortBlockPairWheel E p ell t B C) := by
  rw [shortBlockPairWheel,
    ← avoids_prime_set_iff_coprime _ (fun _ hu => prime_of_mem_block_pair_sources E p ell t B C hu) k,
    Finset.forall_mem_union]

/-- Two grouped rows have one exact pair clock, using both square clips and
the union of their selected veto primes. The blocks need not coincide. -/
theorem shortBlockRaw_pair_eq_residueWindow (E L U : ℕ) {p ell t : ℕ} (B C : Finset ℕ)
    (hp : p.Prime) (hell : ell.Prime) (ht : t.Prime)
    (hpell : p ≠ ell) (hpt : p ≠ t)
    (hellactive : ell * ell ≤ E) (htactive : t * t ≤ E) :
    shortBlockRaw E L U p ell B ∩ shortBlockRaw E L U p t C =
      residueWindow
        (Nat.lcm (Nat.lcm (Nat.lcm 12 ell) t) (shortBlockPairWheel E p ell t B C))
        (shortBlockPairPattern E p ell t B C)
        (lowerCofactor L p) (shortCreditPairClipLength E L U p ell t) := by
  have hset : shortBlockRaw E L U p ell B ∩ shortBlockRaw E L U p t C =
      (shortCreditRaw E L U p ell ∩ shortCreditRaw E L U p t).filter
        (fun k => k.Coprime (shortBlockPairWheel E p ell t B C)) := by
    ext k
    simp only [shortBlockRaw, Finset.mem_inter, Finset.mem_filter,
      ← block_pair_avoids_iff_coprime E p ell t k B C]
    tauto
  rw [hset, shortCreditRaw_pair_eq_residueWindow E L U hp hell ht hpell hpt hellactive htactive,
    shortBlockPairPattern,
    ← residueWindow_intersection
      (Nat.lcm_pos (Nat.lcm_pos (by norm_num : 0 < (12 : ℕ)) hell.pos) ht.pos)
      (shortBlockPairWheel_pos E p ell t B C)]
  ext k
  simp only [Finset.mem_filter, Finset.mem_inter, mem_residueWindow,
    mem_shortWheelUnitPattern _ k (shortBlockPairWheel_pos E p ell t B C)]
  tauto

/-- Exact grouped pair mass, with its proper joint clip and physical tail. -/
theorem shortBlockRaw_pair_card_exact_periods (E L U : ℕ) {p ell t : ℕ} (B C : Finset ℕ)
    (hp : p.Prime) (hell : ell.Prime) (ht : t.Prime)
    (hpell : p ≠ ell) (hpt : p ≠ t)
    (hellactive : ell * ell ≤ E) (htactive : t * t ≤ E) :
    let D := Nat.lcm (Nat.lcm (Nat.lcm 12 ell) t) (shortBlockPairWheel E p ell t B C)
    let R := shortBlockPairPattern E p ell t B C
    let n := shortCreditPairClipLength E L U p ell t
    (shortBlockRaw E L U p ell B ∩ shortBlockRaw E L U p t C).card =
      (n / D) * R.card + (residueWindow D R (lowerCofactor L p) (n % D)).card := by
  dsimp only
  rw [shortBlockRaw_pair_eq_residueWindow E L U B C hp hell ht hpell hpt hellactive htactive]
  exact card_residueWindow_quotient_remainder _ _ (Finset.filter_subset _ _) _ _

end FiveUP.MUR.ReciprocalCofactor
