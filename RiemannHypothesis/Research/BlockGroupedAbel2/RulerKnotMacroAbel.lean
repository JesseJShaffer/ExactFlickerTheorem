module

public import RiemannHypothesis.Research.BlockGroupedAbel2.BlockGroupedAbel2
public import Goldbach.Research.FLogCurves.RulerCuts
public import Goldbach.Research.FLogCurves.RationalPatch
public import Goldbach.Research.FLogCurves.RungContinuity
public import Goldbach.Research.FLogCurves.CurveConcavity
public import Goldbach.Research.FLogCurves.CurvePincer
public import FlickerWaveform.EuclideanAnchorBridge

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.DirectRHBlockGroupedAbel2

@[expose] public section

open FLogPLogGLogCurves FlickerWaveform.EuclideanAnchorBridge Finset

variable {B Q k : ℕ}

def rungCuts (A : Ruler) (k B : ℕ) (i : Fin (B+1)) := A.mark (k+i.val)

def StartsAtTwo (A : Ruler) (k : ℕ) : Prop := A.first ≤ k ∧ A.mark k = 2

theorem native_starts : StartsAtTwo factorialRuler 2 ∧ StartsAtTwo primorialRuler 1 :=
  ⟨⟨by change 1 ≤ 2; norm_num, rfl⟩, ⟨Nat.zero_le _, rfl⟩⟩

theorem primorial_square_knot (j : ℕ) :
    primorialRuler.mark j ^ 2 = squareorialAnchor.prod j := by
  rw [(sc_ef02_squareorial_cuborial_pow_identities j).1, pexp_mark]
  rfl

theorem marks_strict (A : Ruler) (hk : A.first ≤ k) :
    StrictMono (fun i => A.mark (k+i)) := by
  apply strictMono_nat_of_lt_succ
  intro i
  have h := A.grow (hk.trans (Nat.le_add_right k i))
  change A.mark (k+i) < A.mark (k+i+1)
  linarith [A.pos (k+i)]

theorem ruler_partition (A : Ruler) (h : StartsAtTwo A k) (B : ℕ) :
    KnotPartition (rungCuts A k B) (A.mark (k+B)) :=
  ⟨h.2, fun _ _ hij => marks_strict A h.1 (show _ < _ from hij), rfl⟩

/-- An arbitrary final Q can clip the last rung. -/
def clippedRungs (A : Ruler) (k B Q : ℕ) (i : Fin (B+2)) := min (A.mark (k+i.val)) Q

theorem clipped_partition (A : Ruler) (h : StartsAtTwo A k)
    (hl : A.mark (k+B) < Q) (hu : Q ≤ A.mark (k+B+1)) :
    KnotPartition (clippedRungs A k B Q) Q := by
  have hm := marks_strict A h.1
  refine ⟨(min_eq_left ((hm.monotone (Nat.zero_le B)).trans hl.le)).trans h.2, ?_,
    min_eq_right hu⟩
  intro i j hij
  have hv : i.val < j.val := hij
  have hi : i.val ≤ B := Nat.le_of_lt_succ (hv.trans_le (Nat.le_of_lt_succ j.isLt))
  exact (min_le_left _ _).trans_lt (lt_min (hm hv) ((hm.monotone hi).trans_lt hl))

/-- On nonuniform knots it is the second divided difference that has a sign. -/
def slopeDrop (A : Ruler) (x y z : ℚ) :=
  (curve A z - curve A y)/(z-y) - (curve A y - curve A x)/(y-x)

theorem physical_curvature (A : Ruler) {x y z : ℚ}
    (hx : 1 ≤ x) (h : x < y) (h' : y < z) : slopeDrop A x y z < 0 :=
  sub_neg.mpr ((div_lt_div_iff₀ (sub_pos.mpr h') (sub_pos.mpr h)).mpr
    (curve_strict_concavity A hx h h'))

theorem knot_curvature (A : Ruler) (hk : A.first ≤ k) (i : ℕ) :
    slopeDrop A (A.mark (k+i)) (A.mark (k+i+1)) (A.mark (k+i+2)) < 0 := by
  have hm := marks_strict A hk
  exact physical_curvature A (widths_grow A (hk.trans (Nat.le_add_right k i))).1
    (Nat.cast_lt.mpr (hm (Nat.lt_succ_self i)))
    (Nat.cast_lt.mpr (hm (Nat.lt_succ_self (i+1))))

theorem unscaled_knot_second_difference (A : Ruler) (hk : A.first ≤ k) :
    curve A (A.mark (k+2)) - 2*curve A (A.mark (k+1)) + curve A (A.mark k) = 0 := by
  rw [(curve_hits_mark A (hk.trans (Nat.le_add_right k 2))).1,
    (curve_hits_mark A (hk.trans (Nat.le_add_right k 1))).1, (curve_hits_mark A hk).1]
  push_cast
  ring

theorem single_rung_collapse (A : Ruler) {x : ℚ} (hk : A.first ≤ k)
    (hl : (A.mark k : ℚ) ≤ x) (hu : x < A.mark (k+1)) :
    |curve A x - chordQ A x| ≤ 1 / ((A.mark (k+1) : ℚ) - A.mark k) := by
  have hx := (widths_grow A hk).1.trans hl
  have hn := (show (0:ℚ) ≤ 1 by norm_num).trans hx
  have he : rungAt A x = k := (cut_unique A (show 0 < ⌊x⌋₊ from (Nat.le_floor_iff hn).mpr (by simpa using hx))).mpr
    ⟨(Nat.le_floor_iff hn).mpr hl, (Nat.floor_lt hn).mpr hu⟩
  obtain ⟨hlo, hhi, _⟩ := curve_enclosure A hx
  rw [abs_of_nonneg hlo]
  rw [he] at hhi
  exact hhi

theorem native_chord_guards {x : ℚ} (hx : 1 ≤ x) :
    |fLogQ x - chordQ factorialRuler x| ≤ 1 / widthQ factorialRuler (rungAt factorialRuler x) ∧
    |pLogQ x - chordQ primorialRuler x| ≤ 1 / widthQ primorialRuler (rungAt primorialRuler x) := by
  constructor
  · exact single_rung_collapse _ (rational_bracket factorialRuler hx).1.1
      (rational_bracket factorialRuler hx).1.2.1 (rational_bracket factorialRuler hx).2
  · exact single_rung_collapse _ (rational_bracket primorialRuler hx).1.1
      (rational_bracket primorialRuler hx).1.2.1 (rational_bracket primorialRuler hx).2

theorem rational_packet_bound (p G : ℕ → ℚ) {cut : Fin (B+1) → ℕ}
    (hc : KnotPartition cut Q) :
    |∑ q ∈ Icc 2 Q, p q * G q| ≤ |headP p Q * G 2| +
      ∑ b : Fin B, |packet p G Q (cut b.castSucc) (cut b.succ)| := by
  rw [blockGrouped_abel2_exact _ _ hc]
  exact (abs_add_le _ _).trans (add_le_add le_rfl (abs_sum_le_sum_abs _ _))

theorem rulerKnot_twoLevel_abel2_bound (A : Ruler) (h : StartsAtTwo A k) (B : ℕ)
    (p G : ℕ → ℚ) :
    let c := rungCuts A k B
    let Q := A.mark (k+B)
    KnotPartition c Q ∧
    (∀ i, slopeDrop A (A.mark (k+i)) (A.mark (k+i+1)) (A.mark (k+i+2)) < 0) ∧
    |∑ q ∈ Icc 2 Q, p q * G q| ≤ |headP p Q * G 2| +
      ∑ b : Fin B, |packet p G Q (c b.castSucc) (c b.succ)| :=
  ⟨ruler_partition A h B, knot_curvature A h.1, rational_packet_bound p G (ruler_partition A h B)⟩

end

end ExactFlickerTheorem.Research.DirectRHBlockGroupedAbel2
