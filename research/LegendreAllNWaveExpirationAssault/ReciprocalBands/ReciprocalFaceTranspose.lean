import ReciprocalComplementCapacity
import Goldbach.Research.CubicRSC.TrapezoidFactorBijection
import Goldbach.Research.CubicRSC.CubeRootHeadTailSplit

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset CubicRSCTrapezoidGrammar

def manySourceRows (N r t : ℕ) :=
  (shellSet N).filter (fun x => isZRough r x ∧ t ≤ x.primeFactors.card)

variable {N R k d r t : ℕ}

theorem face_column_injection (hd : 0 < d) :
    ((manySourceRows N r t).filter (d ∣ ·)).card ≤
    ((Ioc (N*N/d) ((N*N+2*N)/d)).filter (isZRough r)).card := by
  have ho (x) (hx : x ∈ (manySourceRows N r t).filter (d ∣ ·)) :
      x/d*d = x := Nat.div_mul_cancel (mem_filter.mp hx).2
  apply card_le_card_of_injOn (fun x => x/d)
  · intro x hx
    have he := ho x hx
    obtain ⟨hs,hc,_⟩ := mem_filter.mp (mem_filter.mp hx).1
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hs
    rw [←he] at hc hl hu
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨(Nat.div_lt_iff_lt_mul hd).mpr hl,
      (Nat.le_div_iff_mul_le hd).mpr hu⟩,(bilateral_read.mp hc).1⟩
  intro x hx y hy hh
  exact (ho x hx).symm.trans ((congrArg (· * d) hh).trans (ho y hy))

theorem face_count_swap (hn : 2 ≤ N) (hw : R*(2*R*R)^(k+1) ≤ N) (r : ℕ) :
    (manySourceRows N r (k+2)).card * 2^k ≤
    ∑ T ∈ shortFaces ((Ioc r N).filter Nat.Prime) R N,
      let d := ∏ p ∈ T, p
      ((Ioc (N*N/d) ((N*N+2*N)/d)).filter (isZRough r)).card := by
  let S := shortFaces ((Ioc r N).filter Nat.Prime) R N
  let X := manySourceRows N r (k+2)
  have h1 : X.card * 2^k ≤ ∑ x ∈ X, (S.filter (fun T => (∏ p ∈ T, p) ∣ x)).card := by
    rw [←smul_eq_mul,←sum_const]
    refine sum_le_sum fun x hx => ?_
    obtain ⟨hm,hc,hk⟩ := mem_filter.mp hx
    exact row_faces_lower hm hn hc hk hw
  have h2 : ∑ x ∈ X, (S.filter (fun T => (∏ p ∈ T, p) ∣ x)).card =
      ∑ T ∈ S, (X.filter ((∏ p ∈ T, p) ∣ ·)).card := by
    simp only [card_filter]
    rw [sum_comm]
  refine (h1.trans_eq h2).trans (sum_le_sum fun T hT => face_column_injection ?_)
  exact prod_pos fun p hp => (mem_filter.mp (mem_powerset.mp (mem_filter.mp hT).1 hp)).2.pos

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
