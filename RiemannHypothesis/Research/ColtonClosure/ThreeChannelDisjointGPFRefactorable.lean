module

public import RiemannHypothesis.Research.PegBoard.Oeis111291ColtonAsymptoticAndTail

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.PegBoard
@[expose] public section
noncomputable section
open Finset Real Chebyshev LimitsAndBounds.GPFownershipRules

/-- Channel 2 assigns the *whole* square of the last source to the terminal. -/
def SquareCore (D : ℕ) : Prop := 2 ≤ D ∧ 3 * D.divisors.card ∣ D

def squareEnds (n D : ℕ) := (n/D).sqrt.primesLE \ (gpfOf D).primesLE

theorem squareEnds_spec {n D p : ℕ} (hd : 0 < D) :
    p ∈ squareEnds n D ↔ Fresh D p ∧ D*p^2 ≤ n := by
  rw [squareEnds, mem_sdiff, Nat.mem_primesLE, Nat.mem_primesLE, Nat.le_sqrt,
    Nat.le_div_iff_mul_le hd, mul_comm (p*p), sq]
  exact ⟨fun ⟨⟨h,f⟩,g⟩ => ⟨⟨f,lt_of_not_ge fun e => g ⟨e,f⟩⟩,h⟩,
    fun ⟨⟨f,g⟩,h⟩ => ⟨⟨h,f⟩,fun e => g.not_ge e.1⟩⟩

theorem square_terminal_read {D p : ℕ} (hd : SquareCore D) (f : Fresh D p) :
    gpfOf (D*p^2) = p ∧ IsRefactorable (D*p^2) := by
  have hD : 0 < D := by linarith [hd.1]
  have hp := f.1
  have ha : ∀ q : ℕ, q.Prime → q ∣ D → q ≤ gpfOf D :=
    fun _ hq he => mem_primeSupport_le_gpfOf ((mem_primeSupportFinset_iff hD).mpr ⟨hq,he⟩)
  have hc := hp.coprime_iff_not_dvd.mpr (fun h => f.2.not_ge (ha p hp h))
  have hdp := hd.1.trans (Nat.le_mul_of_pos_right D (pow_pos hp.pos 2))
  constructor
  · obtain ⟨hg,he,_⟩ := gpfOf_prime_and_dvd hdp
    have hlo := mem_primeSupport_le_gpfOf ((mem_primeSupportFinset_iff
      (show 1 ≤ D*p^2 by linarith)).mpr ⟨hp, dvd_mul_of_dvd_right (dvd_pow_self _ (by norm_num)) _⟩)
    rcases hg.dvd_mul.mp he with hx | hx
    · exact False.elim (((ha _ hg hx).trans_lt f.2).not_ge hlo)
    exact (Nat.prime_dvd_prime_iff_eq hg hp).mp (hg.dvd_of_dvd_pow hx)
  · refine ⟨(Nat.mul_pos hD (pow_pos hp.pos 2)).ne',?_⟩
    rw [(hc.symm.pow_right 2).card_divisors_mul, Nat.divisors_prime_pow hp, card_map,
      card_range, mul_comm D.divisors.card]
    exact dvd_mul_of_dvd_left hd.2 _

def singles (n D : ℕ) := (ends n D).image (D*·)
def doubles (n D : ℕ) := (squareEnds n D).image (fun p => D*p^2)

theorem terminal_separation {D E : ℕ} (hd : Core D) (he : SquareCore E) (n : ℕ) :
    Disjoint (singles n D) (doubles n E) := by
  refine disjoint_left.mpr ?_
  intro x hx hy
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
  obtain ⟨q,hq,eq⟩ := mem_image.mp hy
  have fp := ((ends_spec (show 0 < D by linarith [hd.1])).mp hp).1
  have fq := ((squareEnds_spec (show 0 < E by linarith [he.1])).mp hq).1
  have hg := (square_terminal_read he fq).1
  rw [eq, (fresh_read hd.1 fp).1] at hg
  subst q
  rw [sq, ← mul_assoc] at eq
  have e := Nat.mul_right_cancel fp.1.pos eq
  exact fp.2.ne (e ▸ (fresh_read he.1 fq).1)

theorem two_terminal_lower (s t : Finset ℕ) (hs : ∀ D ∈ s, Core D)
    (ht : ∀ D ∈ t, SquareCore D) (n : ℕ) :
    (∑ D ∈ s, (ends n D).card) + (∑ D ∈ t, (squareEnds n D).card) ≤
      countRefactorableNat n := by
  have ps (D) (h : D ∈ s) : 0 < D := by linarith [(hs D h).1]
  have pt (D) (h : D ∈ t) : 0 < D := by linarith [(ht D h).1]
  have dis : Disjoint (s.biUnion (singles n)) (t.biUnion (doubles n)) := by
    refine disjoint_left.mpr ?_
    intro x hx hy
    obtain ⟨D,hD,hd⟩ := mem_biUnion.mp hx
    obtain ⟨E,hE,he⟩ := mem_biUnion.mp hy
    exact disjoint_left.mp (terminal_separation (hs D hD) (ht E hE) n) hd he
  have sdis : (s : Set ℕ).PairwiseDisjoint (singles n) := by
    intro D hD E hE ne
    refine disjoint_left.mpr ?_
    intro x hx hy
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    obtain ⟨q,hq,eq⟩ := mem_image.mp hy
    exact ne (fresh_injective (hs D hD).1 (hs E hE).1 ((ends_spec (ps D hD)).mp hp).1
      ((ends_spec (ps E hE)).mp hq).1 eq.symm).1
  have tdis : (t : Set ℕ).PairwiseDisjoint (doubles n) := by
    intro D hD E hE ne
    refine disjoint_left.mpr ?_
    intro x hx hy
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    obtain ⟨q,hq,eq⟩ := mem_image.mp hy
    have fp := ((squareEnds_spec (pt D hD)).mp hp).1
    have fq := ((squareEnds_spec (pt E hE)).mp hq).1
    have hh := (square_terminal_read (ht E hE) fq).1
    rw [eq, (square_terminal_read (ht D hD) fp).1] at hh
    subst q
    exact ne (Nat.mul_right_cancel (pow_pos fp.1.pos 2) eq.symm)
  have sc (D) (h : D ∈ s) : (ends n D).card = (singles n D).card :=
    (card_image_of_injective _ (fun _ _ e => Nat.mul_left_cancel (ps D h) e)).symm
  have tc (D) (h : D ∈ t) : (squareEnds n D).card = (doubles n D).card :=
    (card_image_of_injective _ (fun _ _ e => Nat.pow_left_injective (by norm_num : 2 ≠ 0)
      (Nat.mul_left_cancel (pt D h) e))).symm
  rw [sum_congr rfl sc, sum_congr rfl tc, ← card_biUnion sdis, ← card_biUnion tdis,
    ← card_union_of_disjoint dis]
  apply card_le_card
  intro x hx
  rcases mem_union.mp hx with h | h
  · obtain ⟨D,hD,hx⟩ := mem_biUnion.mp h
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    obtain ⟨f,u⟩ := (ends_spec (ps D hD)).mp hp
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos (ps D hD) f.1.pos,u⟩,core_hit (hs D hD) f⟩
  · obtain ⟨D,hD,hx⟩ := mem_biUnion.mp h
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    obtain ⟨f,u⟩ := (squareEnds_spec (pt D hD)).mp hp
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos (pt D hD) (pow_pos f.1.pos 2),u⟩,
      (square_terminal_read (ht D hD) f).2⟩

/-- Each base has its own finite collection of eligible penultimate primes. -/
theorem three_channel_disjoint_refactorable_lower (s t b : Finset ℕ)
    (a : ℕ → Finset ℕ) {L : ℕ} (hs : ∀ D ∈ s, Core D ∧ D ≤ L)
    (ht : ∀ D ∈ t, SquareCore D) (hb : ∀ D ∈ b, Base D)
    (ha : ∀ D ∈ b, ∀ p ∈ a D, Fresh D p ∧ L < D*p) (n : ℕ) :
    (∑ D ∈ s, (ends n D).card) + (∑ D ∈ t, (squareEnds n D).card) +
    (∑ D ∈ b, ∑ p ∈ a D, (ends n (D*p)).card) ≤ countRefactorableNat n := by
  let c (D : ℕ) := (a D).image (D*·)
  have hcut : Disjoint s (b.biUnion c) := by
    refine disjoint_left.mpr ?_
    intro x hx hy
    obtain ⟨D,hD,h⟩ := mem_biUnion.mp hy
    obtain ⟨p,hp,rfl⟩ := mem_image.mp h
    exact (ha D hD p hp).2.not_ge (hs _ hx).2
  have hdis : (b : Set ℕ).PairwiseDisjoint c := by
    intro D hD E hE ne
    refine disjoint_left.mpr ?_
    intro x hx hy
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    obtain ⟨q,hq,eq⟩ := mem_image.mp hy
    exact ne (fresh_injective (hb D hD).1 (hb E hE).1 (ha D hD p hp).1
      (ha E hE q hq).1 eq.symm).1
  have hun (D) (hD : D ∈ s ∪ b.biUnion c) : Core D := by
    rcases mem_union.mp hD with h|h
    · exact (hs D h).1
    obtain ⟨E,hE,h⟩ := mem_biUnion.mp h
    obtain ⟨p,hp,rfl⟩ := mem_image.mp h
    exact base_step (hb E hE) (ha E hE p hp).1
  have e (D) (hD : D ∈ b) : (∑ x ∈ c D, (ends n x).card) =
      ∑ p ∈ a D, (ends n (D*p)).card := by
    apply sum_image
    exact fun _ _ _ _ h => Nat.mul_left_cancel (show 0 < D by linarith [(hb D hD).1]) h
  have res := two_terminal_lower _ t hun ht n
  rw [sum_union hcut, sum_biUnion hdis, sum_congr rfl e, add_right_comm] at res
  exact res

end
end
end ExactFlickerTheorem.Research.PegBoard
