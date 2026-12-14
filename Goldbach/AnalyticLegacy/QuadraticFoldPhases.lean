import Goldbach.Research.MirroredMUR.ShellClockPrediction
import Goldbach.Research.PairedContinuation.LegendrePrimorialFrameShield
import Mathlib.NumberTheory.JacobiSum.Basic

/-! Simultaneously exclude square offsets on the two reflected arms.
The Jacobi sum counts the protected phases for every prescribed target. -/

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.AnalyticLegacy.QuadraticFoldPhases

open Goldbach.Research
open Goldbach.Research.MirroredMUR

section Field

open scoped Classical
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

noncomputable def nonsquarePairs (c : F) : Finset F := by
  classical
  exact Finset.univ.filter (fun d => ¬IsSquare d ∧ ¬IsSquare (c-d))

private theorem nonsquare_weight (x : F) :
    (1 : MulChar F ℤ) x - quadraticChar F x = if ¬IsSquare x then 2 else 0 := by
  classical
  by_cases hx : x = 0
  · subst x
    simp [MulChar.map_zero]
  rw [MulChar.one_apply (isUnit_iff_ne_zero.mpr hx)]
  by_cases sqr : IsSquare x
  · simp [sqr, (quadraticChar_one_iff_isSquare hx).mpr sqr]
  · simp [sqr, quadraticChar_neg_one_iff_not_isSquare.mpr sqr]

private theorem nonsquare_pair_sum (c : F) :
    4 * ((nonsquarePairs c).card : ℤ) =
      ∑ x : F, ((1 : MulChar F ℤ) x - quadraticChar F x) *
        ((1 : MulChar F ℤ) (c-x) - quadraticChar F (c-x)) := by
  classical
  have row (x : F) :
      ((1 : MulChar F ℤ) x - quadraticChar F x) * ((1 : MulChar F ℤ) (c-x) - quadraticChar F (c-x)) =
      if ¬IsSquare x ∧ ¬IsSquare (c-x) then (4 : ℤ) else 0 := by
    rw [nonsquare_weight, nonsquare_weight]
    by_cases l : IsSquare x <;> by_cases u : IsSquare (c-x) <;> simp [l,u]
  simp_rw [row]
  rw [← Finset.sum_filter]
  simp [nonsquarePairs, mul_comm]

/-- At a nonzero sum of deficits, the two-arm shield has one of two
cardinalities, selected by the character of that physical sum. -/
theorem nonsquare_pairs_nonzero {c : F} (odd : ringChar F ≠ 2) (nz : c ≠ 0) :
    4 * ((nonsquarePairs c).card : ℤ) =
      Fintype.card F - 2 + 2 * quadraticChar F c - quadraticChar F (-1) := by
  classical
  let e : MulChar F ℤ := 1
  let χ := quadraticChar F
  have unitC : e c = 1 := MulChar.one_apply (isUnit_iff_ne_zero.mpr nz)
  have reindex := Equiv.sum_comp (Equiv.mulLeft₀ c nz)
    (fun x : F => (e x - χ x) * (e (c-x) - χ (c-x)))
  have expansion (x : F) :
      (e (c*x) - χ (c*x)) * (e (c-c*x) - χ (c-c*x)) =
      e x * e (1-x) - χ c * (e x * χ (1-x)) - χ c * (χ x * e (1-x)) +
        χ c ^ 2 * (χ x * χ (1-x)) := by
    rw [show c-c*x = c*(1-x) by ring, map_mul, map_mul, map_mul, map_mul, unitC]
    ring
  have nontrivial : χ ≠ 1 := quadraticChar_ne_one odd
  have inv : χ⁻¹ = χ := (quadraticChar_isQuadratic F).inv
  have joint := jacobiSum_nontrivial_inv nontrivial
  rw [inv] at joint
  rw [nonsquare_pair_sum]
  change (∑ x : F, (e x - χ x)*(e (c-x) - χ (c-x))) = _
  rw [← reindex]
  change (∑ x : F, (e (c*x) - χ (c*x))*(e (c-c*x) - χ (c-c*x))) = _
  simp_rw [expansion]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
  change jacobiSum e e - χ c * jacobiSum e χ - χ c * jacobiSum χ e +
    χ c^2 * jacobiSum χ χ = _
  rw [show e = 1 from rfl, jacobiSum_one_one, jacobiSum_one_nontrivial nontrivial,
    jacobiSum_comm χ 1, jacobiSum_one_nontrivial nontrivial, joint,
    show χ c^2 = 1 from quadraticChar_sq_one nz]
  ring

/-- At zero deficit sum, a square -1 preserves all nonsquares under reflection. -/
theorem nonsquare_pairs_zero (odd : ringChar F ≠ 2) (minus : IsSquare (-1 : F)) :
    2 * ((nonsquarePairs (0 : F)).card : ℤ) = Fintype.card F - 1 := by
  classical
  have same : nonsquarePairs (0 : F) = Finset.univ.filter (fun x : F => ¬IsSquare x) := by
    ext x
    simp only [nonsquarePairs, Finset.mem_filter, Finset.mem_univ, true_and, zero_sub]
    exact ⟨And.left, fun missing => ⟨missing, fun sqr => missing (by simpa using minus.mul sqr)⟩⟩
  have trivial_sum : ∑ x : F, (1 : MulChar F ℤ) x = Fintype.card F - 1 := by
    rw [MulChar.sum_one_eq_card_units, Fintype.card_eq_card_units_add_one (α := F)]
    push_cast
    ring
  have total : (∑ x : F, ((1 : MulChar F ℤ) x - quadraticChar F x)) = Fintype.card F - 1 := by
    rw [Finset.sum_sub_distrib, trivial_sum, quadraticChar_sum_zero odd, sub_zero]
  simp_rw [nonsquare_weight] at total
  rw [← Finset.sum_filter] at total
  simpa [same, mul_comm] using total

/-- A nonsquare -1 swaps the two zero-sum populations. -/
theorem nonsquare_pairs_zero_empty (minus : ¬IsSquare (-1 : F)) :
    nonsquarePairs (0 : F) = ∅ := by
  classical
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro d hd
  obtain ⟨l, u⟩ := (Finset.mem_filter.mp hd).2
  have χd := quadraticChar_neg_one_iff_not_isSquare.mpr l
  have χu := quadraticChar_neg_one_iff_not_isSquare.mpr u
  have χm := quadraticChar_neg_one_iff_not_isSquare.mpr minus
  rw [zero_sub, ← neg_one_mul, map_mul, χm, χd] at χu
  norm_num at χu

end Field

/-- On every prime 1 mod 4 of size at least 13, even the least favorable
target retains (p-5)/4 protected phases. -/
theorem nonsquare_pair_floor {p : ℕ} [Fact p.Prime] (rail : p%4 = 1) (large : 13 ≤ p)
    (c : ZMod p) : (p-5)/4 ≤ (nonsquarePairs c).card := by
  have odd : ringChar (ZMod p) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]
    exact Nat.ne_of_gt (by linarith)
  have minus : IsSquare (-1 : ZMod p) :=
    (ZMod.exists_sq_eq_neg_one_iff).mpr (by rw [rail]; norm_num)
  apply Nat.div_le_of_le_mul
  refine (Nat.cast_le (α := ℤ)).mp ?_
  rw [Nat.cast_sub (by linarith : 5 ≤ p)]
  push_cast
  by_cases zero : c = 0
  · subst c
    have mass := nonsquare_pairs_zero odd minus
    rw [ZMod.card] at mass
    linarith [Int.natCast_nonneg p]
  have mass := nonsquare_pairs_nonzero odd zero
  have neg : (-1 : ZMod p) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  rw [ZMod.card, (quadraticChar_one_iff_isSquare neg).mpr minus] at mass
  rcases quadraticChar_dichotomy zero with pos | neg
  · rw [pos] at mass
    linarith
  · rw [neg] at mass
    linarith

open Goldbach.Research.PairedContinuation.FrameShield

/-- Copy residues of the physical address b+W*j whose two square deficits
are both nonsquares. The upper address is read by reflection at E. -/
noncomputable def protectedCopyPhases (p E u v W b : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range p).filter fun j =>
    let a := (b : ZMod p) + (W : ZMod p)*j
    ¬IsSquare ((u : ZMod p)^2-a) ∧ ¬IsSquare ((v : ZMod p)^2-((E : ZMod p)-a))

theorem mem_protectedCopyPhases {p E u v W b j : ℕ} : j ∈ protectedCopyPhases p E u v W b ↔
    j < p ∧ ¬IsSquare ((u : ZMod p)^2-((b : ZMod p)+W*j)) ∧
    ¬IsSquare ((v : ZMod p)^2-((E : ZMod p)-((b : ZMod p)+W*j))) := by
  classical
  simp [protectedCopyPhases]

/-- The physical copy map is a bijection onto the Jacobi-sum population
when the new source does not divide the old wave. -/
theorem protected_copy_count {p : ℕ} [Fact p.Prime] (E u v W b : ℕ) (fresh : ¬p ∣ W) :
    (protectedCopyPhases p E u v W b).card =
      (nonsquarePairs ((u : ZMod p)^2+(v : ZMod p)^2-E)).card := by
  classical
  have unitW : (W : ZMod p) ≠ 0 := (ZMod.natCast_eq_zero_iff ..).not.mpr fresh
  let left (x : ZMod p) := (u : ZMod p)^2-((b : ZMod p)+W*x)
  have reflect (x : ZMod p) : (u : ZMod p)^2+(v : ZMod p)^2-E-left x =
      (v : ZMod p)^2-((E : ZMod p)-((b : ZMod p)+W*x)) := by dsimp [left]; ring
  refine Finset.card_bij (fun j _ => left j) ?_ ?_ ?_
  · intro j hj
    obtain ⟨_, l, r⟩ := mem_protectedCopyPhases.mp hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, l, (reflect _).symm ▸ r⟩
  · intro i hi j hj eqn
    have times : (W : ZMod p)*i = W*j := add_left_cancel (sub_right_inj.mp eqn)
    have eqv := congrArg ZMod.val (mul_left_cancel₀ unitW times)
    simpa only [ZMod.val_natCast, Nat.mod_eq_of_lt (mem_protectedCopyPhases.mp hi).1,
      Nat.mod_eq_of_lt (mem_protectedCopyPhases.mp hj).1] using eqv
  · intro x hx
    let j := ((u : ZMod p)^2-b-x)/W
    have back : left j.val = x := by
      rw [ZMod.natCast_zmod_val]
      dsimp [left,j]
      field_simp
      ring
    obtain ⟨l,r⟩ := (Finset.mem_filter.mp hx).2
    have lower : ¬IsSquare (left j.val) := back.symm ▸ l
    refine ⟨j.val, mem_protectedCopyPhases.mpr ⟨j.val_lt, lower, ?_⟩, back⟩
    rw [← reflect,back]
    exact r

theorem protected_copy_floor {p : ℕ} [Fact p.Prime] (rail : p%4=1) (large : 13 ≤ p)
    (E u v W b : ℕ) (fresh : ¬p ∣ W) :
    (p-5)/4 ≤ (protectedCopyPhases p E u v W b).card := by
  rw [protected_copy_count E u v W b fresh]
  exact nonsquare_pair_floor rail large _

open scoped Classical in
/-- A source already present in the primorial freezes its phase across
every copy of a fixed base address. -/
theorem protected_copy_frozen {p W : ℕ} (fixed : p ∣ W) (E u v b : ℕ) :
    protectedCopyPhases p E u v W b =
      if ¬IsSquare ((u : ZMod p)^2-b) ∧ ¬IsSquare ((v : ZMod p)^2-((E : ZMod p)-b))
      then Finset.range p else ∅ := by
  classical
  have zero : (W : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff ..).mpr fixed
  ext j
  rw [mem_protectedCopyPhases, zero, zero_mul, add_zero]
  split <;> simp_all

/-- Sharp distribution-free boundary correction for a physically clipped
sequence of copies. A partial block can omit at most the number of unseen copies. -/
theorem clipped_phase_floor {p : ℕ} (pos : 0 < p) (C : Finset ℕ) (bounds : ∀ j ∈ C, j < p)
    (start length : ℕ) :
    length/p*C.card+(length%p+C.card-p) ≤
      ((Finset.Ico start (start+length)).filter (fun j => j%p ∈ C)).card := by
  let b := start+(length/p)*p
  let r := length%p
  have endpt : start+length=b+r := by
    dsimp [b,r]
    have := Nat.div_add_mod length p
    rw [Nat.mul_comm p] at this
    rw [Nat.add_assoc, this]
  have rle : r ≤ p := (Nat.mod_lt _ pos).le
  have startle : start ≤ b := Nat.le_add_right ..
  have full := phases_in_one_wave C bounds b
  have two : b ≤ b+r := Nat.le_add_right ..
  rw [← Finset.Ico_union_Ico_eq_Ico two (Nat.add_le_add_left rle b), Finset.filter_union] at full
  have miss := Finset.card_filter_le (Finset.Ico (b+r) (b+p)) (fun j => j%p ∈ C)
  rw [Nat.card_Ico, Nat.add_sub_add_left] at miss
  have gross := Finset.card_union_le ((Finset.Ico b (b+r)).filter (fun j => j%p ∈ C))
    ((Finset.Ico (b+r) (b+p)).filter (fun j => j%p ∈ C))
  rw [full] at gross
  rw [endpt, ← Finset.Ico_union_Ico_eq_Ico startle two, Finset.filter_union,
    Finset.card_union_of_disjoint (Finset.disjoint_filter_filter
      (Finset.Ico_disjoint_Ico_consecutive start b (b+r)))]
  change _ ≤ ((Finset.Ico start (start+length/p*p)).filter _).card + _
  rw [phases_in_wave_blocks C bounds]
  refine Nat.add_le_add_left (Nat.sub_le_iff_le_add.mpr ?_) _
  change r + C.card ≤ _
  linarith [Nat.sub_add_cancel rle]

/-- Distinct sources can shield different pairs of square centers on the
same physical copy. Each fixed copy rail has a positive product supply. -/
theorem multi_center_copy_floor (P : Finset ℕ) {rail : ℕ} (hr : rail < 12)
    (E W b : ℕ) (u v : ℕ → ℕ)
    (sources : ∀ p ∈ P, p.Prime ∧ p%4=1 ∧ 13 ≤ p ∧ ¬p ∣ W) :
    (∏ p ∈ P, (p-5)/4) ≤
      (phaseBank P rail (fun p => protectedCopyPhases p E (u p) (v p) W b)).card := by
  rw [phaseBank_card _ hr _ (fun p hp => ⟨(sources p hp).1, by linarith [(sources p hp).2.2.1]⟩)
    (fun _ _ _ h => (mem_protectedCopyPhases.mp h).1)]
  apply Finset.prod_le_prod
  intro p hp
  obtain ⟨prime,railp,large,fresh⟩ := sources p hp
  let : Fact p.Prime := ⟨prime⟩
  exact protected_copy_floor railp large _ _ _ _ _ fresh

/-- Clear both deficits at any one source, counting a multiply protected
physical copy just once. The complementary local populations multiply. -/
theorem union_of_copy_shields (P : Finset ℕ) {rail : ℕ} (hr : rail < 12)
    (E u v W b : ℕ) (sources : ∀ p ∈ P, p.Prime ∧ 5 ≤ p) :
    let all := phaseBank P rail Finset.range
    let shield := all.filter (fun j => ∃ p ∈ P, j%p ∈ protectedCopyPhases p E u v W b)
    shield.card + (∏ p ∈ P, (p-(protectedCopyPhases p E u v W b).card)) = ∏ p ∈ P, p := by
  classical
  intro all shield
  let misses (p : ℕ) := Finset.range p \ protectedCopyPhases p E u v W b
  have part : all \ shield = phaseBank P rail misses := by
    ext j
    simp only [all, shield, misses, phaseBank, Finset.mem_filter, Finset.mem_range,
      Finset.mem_sdiff]
    constructor
    · rintro ⟨mem, none⟩
      exact ⟨mem.1,mem.2.1,fun p hp => ⟨mem.2.2 p hp,fun fired =>
        none ⟨mem,p,hp,fired⟩⟩⟩
    · rintro ⟨bound,phase,miss⟩
      exact ⟨⟨bound,phase,fun p hp => (miss p hp).1⟩,fun ⟨_,p,hp,hit⟩ => (miss p hp).2 hit⟩
  have total := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset
    (fun j => ∃ p ∈ P, j%p ∈ protectedCopyPhases p E u v W b) all)
  change (all \ shield).card+shield.card=all.card at total
  have subset (p : ℕ) : protectedCopyPhases p E u v W b ⊆ Finset.range p :=
    fun _ hj => Finset.mem_range.mpr (mem_protectedCopyPhases.mp hj).1
  have localCard (p : ℕ) : (misses p).card = p-(protectedCopyPhases p E u v W b).card := by
    exact (Finset.card_sdiff_of_subset (subset p)).trans (by rw [Finset.card_range])
  have missed := phaseBank_card P hr misses sources
    (fun _ _ _ h => Finset.mem_range.mp (Finset.mem_sdiff.mp h).1)
  simp_rw [localCard] at missed
  rw [part, missed] at total
  dsimp only [all] at total
  rw [phaseBank_card _ hr _ sources (fun _ _ _ h => Finset.mem_range.mp h)] at total
  simpa only [Finset.card_range, add_comm] using total

private theorem forbid_integral_square {p m n : ℕ} (clear : ¬IsSquare ((m : ZMod p)^2-n))
    (k : ℕ) : n+k^2 ≠ m^2 := by
  intro eq
  apply clear
  refine ⟨(k : ZMod p), ?_⟩
  have eq' := congrArg (fun t : ℕ => (t : ZMod p)) eq
  push_cast at eq'
  linear_combination -eq'

/-- Incoming square-shielded copies need only the shortened head pulses on
both arms to be native Goldbach winners on the two physical shells. -/
theorem winner_of_protected_copy {p E L U t v W b j width : ℕ} (pos : 0 < width)
    (oriented : 2 ≤ b+W*j ∧ b+W*j ≤ E/2) (l3 : 3 ≤ L) (u3 : 3 ≤ U)
    (lower : L^2 < b+W*j ∧ b+W*j < (L+1)^2)
    (upper : U^2 < E-(b+W*j) ∧ E-(b+W*j) < (U+1)^2)
    (lb : t*(t+4) < 2*L) (ub : v*(v+4) < 2*U)
    (row : j%p ∈ protectedCopyPhases p E (L+1) (U+1) W b)
    (odds : (b+W*j)%2=1 ∧ (E-(b+W*j))%2=1)
    (heads : scheduledHeadHits (L-(t+1)) (b+W*j) = ∅ ∧
      scheduledHeadHits (U-(v+1)) (E-(b+W*j)) = ∅) :
    b+W*j ∈ FlickerFTDMTransmission.frameWinners width E := by
  obtain ⟨_,left,right⟩ := mem_protectedCopyPhases.mp row
  simp only [ZMod.natCast_mod] at left right
  apply (paired_short_shell_forecast pos oriented l3 u3 lower upper lb ub).mpr
  refine ⟨⟨odds.1, forbid_integral_square (p := p) ?_, heads.1⟩,
    ⟨odds.2, forbid_integral_square (p := p) ?_, heads.2⟩⟩
  · simpa only [Nat.cast_add, Nat.cast_mul] using left
  · simpa only [Nat.cast_sub (oriented.2.trans (Nat.div_le_self E 2)), Nat.cast_add, Nat.cast_mul] using right

end ExactFlickerTheorem.Goldbach.AnalyticLegacy.QuadraticFoldPhases
