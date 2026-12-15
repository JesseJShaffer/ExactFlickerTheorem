import Goldbach.Research.PairedContinuation.LegendreHeadAlignedPulseAndPhaseFreeWideBridge
import Goldbach.Research.CubicRSC.TrapezoidFactorBijection
import Goldbach.Research.PairedContinuation.FourthRootGeodeFacesAndRankTwoSpeciesBridge

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Goldbach.Research.PairedContinuation.LegendreHeadAlignedPulseAndPhaseFreeWideBridge (shellIoc)
open Finset CubicRSCTrapezoidGrammar
open Goldbach.Research.PairedContinuation.FourthRootGeodeFacesAndRankTwoSpeciesBridge

variable {N r m a : ℕ}

theorem square_quotient_difference (h : 0 < a) (H : ℕ) :
    H/((a+1)*(a+1)) + H/(a+1) ≤ H/a := by
  have h1 := Nat.div_mul_le_self H (a+1)
  have h2 := Nat.div_mul_le_self H ((a+1)*(a+1))
  rw [Nat.le_div_iff_mul_le h]
  apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos a)
  have h3 := Nat.mul_le_mul_left (H/((a+1)*(a+1))) (Nat.mul_le_mul_right (a+1)
    (Nat.le_succ a))
  nlinarith only [h2,h3,Nat.mul_le_mul_right a h1]

theorem square_cut_mass (hr : 1 ≤ r) (hm : r ≤ m) (N : ℕ) :
    (∑ p ∈ Ioc r m, ((shellSet N).filter (fun x => p*p ∣ x)).card) + 2*N/m ≤
    2*N/r + (m-r) := by
  induction m,hm using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [sum_Ioc_succ_top hm]
    have hs := shell_square_source_count N (m+1) (Nat.succ_pos _)
    rw [show shellIoc N = shellSet N by
      unfold shellIoc shellSet
      rw [show (N+1)*(N+1) = N*N+2*N+1 by ring,Nat.add_sub_cancel]] at hs
    linarith only [ih,hs,square_quotient_difference (hr.trans hm) (2*N),
      Nat.sub_add_cancel hm,Nat.sub_add_cancel (Nat.le_succ_of_le hm)]

def squareBaseCells (N t : ℕ) :=
  shellSet N ∩ ((Icc 1 N).image (fun p => p^2*t))

theorem square_cofactor_injection (ht : 1 ≤ a) (N : ℕ) :
    (squareBaseCells N a).card ≤ 1 := by
  apply card_le_one.mpr
  intro x hx y hy
  obtain ⟨hx,hx'⟩ := mem_inter.mp hx
  obtain ⟨hy,hy'⟩ := mem_inter.mp hy
  obtain ⟨p,_,rfl⟩ := mem_image.mp hx'
  obtain ⟨q,_,rfl⟩ := mem_image.mp hy'
  have he := shell_fixed_cofactor_square_unique (N := N) (p := p) (q := q) ht
    (by rw [sq N]; exact mem_Ioc.mp hx) (by rw [sq N]; exact mem_Ioc.mp hy)
  rw [he]

theorem square_large_placed {p x : ℕ} (hn : 2 ≤ N) (hr : 1 ≤ r) (hx : x ∈ shellSet N)
    (hp : N/r < p) (hd : p*p ∣ x) :
    x ∈ (Icc 1 (2*r^2)).biUnion (squareBaseCells N) := by
  obtain ⟨a,rfl⟩ := hd
  obtain ⟨hl,hu⟩ := mem_Ioc.mp hx
  have h1 : 1 ≤ a := Nat.pos_of_ne_zero fun e => by rw [e,mul_zero] at hl; exact Nat.not_lt_zero _ hl
  have h2 : 1 ≤ p := (Nat.zero_le _).trans_lt hp
  have h3 : p ≤ N := by
    by_contra! h
    nlinarith only [hu,Nat.le_mul_of_pos_right (p*p) h1, Nat.mul_le_mul h h]
  have h4 : a ≤ 2*r^2 := by
    have h5 : N < p*r := (Nat.div_lt_iff_lt_mul hr).mp hp
    apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (Nat.zero_lt_of_lt hn) (Nat.zero_lt_of_lt hn))
    calc
      _ ≤ p*r*(p*r)*a := Nat.mul_le_mul_right _ (Nat.mul_le_mul h5.le h5.le)
      _ = p*p*a*(r*r) := by ring
      _ ≤ (2*(N*N))*(r*r) := Nat.mul_le_mul_right _ (by
        linarith only [hu,Nat.mul_le_mul_right N hn])
      _ = _ := by ring
  exact mem_biUnion.mpr ⟨a,mem_Icc.mpr ⟨h1,h4⟩,
    mem_inter.mpr ⟨hx,mem_image.mpr ⟨p,mem_Icc.mpr ⟨h2,h3⟩,by rw [sq]⟩⟩⟩

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
