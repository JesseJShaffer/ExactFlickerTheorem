module

public import Goldbach.Research.PegBoard.Erdos939PowerfulSumsAllRGe6
public import PrimePulseGenerator.RecursivePrimeWaveBankPromotion

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.PegBoardErdos939And961
@[expose] public section
open Finset
open PrimePulseGenerator.RecursivePrimeWaveBankPromotion

variable {a b : ℕ}

theorem full_mul_cube (h : NatFull 3 a) (t : ℕ) : NatFull 3 (a*t^3) := by
  intro p hp
  obtain ⟨pr,d,ne⟩ := Nat.mem_primeFactors.mp hp
  rcases pr.dvd_mul.mp d with e|e
  · exact dvd_mul_of_dvd_left (h p (Nat.mem_primeFactors.mpr
      ⟨pr,e,left_ne_zero_of_mul ne⟩)) _
  exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (pr.dvd_of_dvd_pow e) _) _

/-- Retain the factor 3 in the entire triangle. It need not stay in the same arm. -/
def cubicPair (a b : ℕ) : Prop :=
  0 < b ∧ b < a ∧ a.Coprime b ∧ 3 ∣ a*b*(a+b) ∧
    NatFull 3 a ∧ NatFull 3 b ∧ NatFull 3 (a+b)

theorem cubic_seed : cubicPair (3^5*(2*73)^3) (271^3) := by
  refine ⟨by norm_num,by norm_num,?_,?_,full_mul_cube ?_ _,full_pow _ _,?_⟩
  · rw [Nat.coprime_iff_gcd_eq_one]; rfl
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_pow_self _ (by norm_num)) _) _) _
  · intro p h
    obtain ⟨pr,d,_⟩ := Nat.mem_primeFactors.mp h
    rw [(Nat.prime_dvd_prime_iff_eq pr Nat.prime_three).mp (pr.dvd_of_dvd_pow d)]
    exact pow_dvd_pow _ (by norm_num)
  · rw [show 3^5*(2*73)^3+271^3 = 919^3 by norm_num]
    exact full_pow _ _

theorem cubic_tangent (h : b ≤ a) :
    a*(a+2*b)^3 = b*(2*a+b)^3 + (a+b)*(a-b)^3 := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_sub_cancel_left]
  ring

theorem tangent_primitive (h : a.Coprime b) (d : 3 ∣ a*b*(a+b)) :
    (a*(a+2*b)^3).Coprime (b*(2*a+b)^3) := by
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra e
  obtain ⟨p,pr,dp⟩ := Nat.exists_prime_and_dvd e
  have left := dp.trans (Nat.gcd_dvd_left _ _)
  have right := dp.trans (Nat.gcd_dvd_right _ _)
  have bad (x : p ∣ a) (y : p ∣ b) : False :=
    pr.not_dvd_one (h.gcd_eq_one ▸ Nat.dvd_gcd x y)
  rcases pr.dvd_mul.mp left with x|x
  · rcases pr.dvd_mul.mp right with y|y
    · exact bad x y
    exact bad x ((Nat.dvd_add_right (dvd_mul_of_dvd_right x _)).mp (pr.dvd_of_dvd_pow y))
  have u := pr.dvd_of_dvd_pow x
  have l (y : p ∣ b) : False := bad ((Nat.dvd_add_left (dvd_mul_of_dvd_right y _)).mp u) y
  rcases pr.dvd_mul.mp right with y|y
  · exact l y
  have v := pr.dvd_of_dvd_pow y
  have db : p ∣ 3*b := by
    have z := dvd_mul_of_dvd_right u 2
    rw [show 2*(a+2*b) = (2*a+b)+3*b by ring] at z
    exact (Nat.dvd_add_right v).mp z
  rcases pr.dvd_mul.mp db with z|z
  · have pe := (Nat.prime_dvd_prime_iff_eq pr Nat.prime_three).mp z
    have h3 : p ∣ a*b*(a+b) := pe.symm ▸ d
    rcases pr.dvd_mul.mp h3 with w|w
    · rcases pr.dvd_mul.mp w with i|i
      · exact l ((Nat.dvd_add_right (dvd_mul_of_dvd_right i _)).mp v)
      exact l i
    rw [show a+2*b = a+b+b by ring] at u
    exact l ((Nat.dvd_add_right w).mp u)
  exact l z

theorem cubic_next (h : cubicPair a b) :
    ∃ s t, cubicPair s t ∧ a+b < s+t := by
  obtain ⟨hb,lt,cp,d,fa,fb,fc⟩ := h
  let A := a*(a+2*b)^3
  let B := b*(2*a+b)^3
  let C := (a+b)*(a-b)^3
  have eqn : A = B+C := cubic_tangent lt.le
  have ha : 1 < a := by linarith
  have bc : 0 < B := by unfold B; positivity
  have cc : 0 < C := mul_pos (by linarith) (pow_pos (Nat.sub_pos_of_lt lt) _)
  have inc : a+b < A := by
    have v := Nat.le_self_pow (by norm_num : 3 ≠ 0) (a+2*b)
    exact (show a+b < a+2*b by linarith).trans_le (v.trans (Nat.le_mul_of_pos_left _ (by linarith)))
  have cop : B.Coprime C := by
    have z : A.Coprime B := tangent_primitive cp d
    rw [eqn] at z
    exact Nat.coprime_iff_gcd_eq_one.mpr (Nat.dvd_one.mp (by
      rw [← z.gcd_eq_one]
      exact Nat.dvd_gcd (dvd_add (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _))
        (Nat.gcd_dvd_left _ _)))
  have dn : 3 ∣ B*C*(B+C) := by
    rw [← eqn]
    have hd : a*b*(a+b) ∣ B*C*A := by
      refine ⟨(a+2*b)^3*(2*a+b)^3*(a-b)^3,?_⟩
      unfold A B C; ring
    exact d.trans hd
  have ne : B ≠ C := by
    intro e
    have k := cop.eq_one_of_dvd (e ▸ dvd_refl B)
    linarith
  have total : NatFull 3 (B+C) := eqn ▸ full_mul_cube fa (a+2*b)
  rcases ne.lt_or_gt with l|l
  · exact ⟨C,B,⟨bc,l,cop.symm,by rwa [mul_comm C,add_comm C],
      full_mul_cube fc _,full_mul_cube fb _,by rwa [add_comm]⟩,by linarith⟩
  exact ⟨B,C,⟨cc,l,cop,dn,full_mul_cube fb _,full_mul_cube fc _,total⟩,by linarith⟩

theorem cubic_above (n : ℕ) : ∃ a b, cubicPair a b ∧ n < a+b := by
  induction n with
  | zero => exact ⟨_,_,cubic_seed,by norm_num⟩
  | succ n ih =>
    obtain ⟨a,b,h,gt⟩ := ih
    obtain ⟨s,t,k,e⟩ := cubic_next h
    exact ⟨s,t,k,by linarith⟩

theorem erdos_939_triples :
    {(a,b,c) | FinsetCoprime {a,b,c} ∧ 0 < a ∧ 0 < b ∧
      NatFull 3 a ∧ NatFull 3 b ∧ NatFull 3 c ∧ a+b = c}.Infinite := by
  intro hf
  obtain ⟨n,hn⟩ := (hf.image (fun t => t.2.2)).bddAbove
  obtain ⟨a,b,⟨hb,l,h,_,fa,fb,fc⟩,gt⟩ := cubic_above (genPrimeAt n)
  have gcd : FinsetCoprime {a,b,a+b} := by
    apply Nat.dvd_one.mp
    rw [← h.gcd_eq_one]
    exact Nat.dvd_gcd (gcd_dvd (by simp : a ∈ ({a,b,a+b} : Finset ℕ)))
      (gcd_dvd (by simp : b ∈ ({a,b,a+b} : Finset ℕ)))
  exact (genPrimeAt_strictMono.id_le n).trans_lt gt |>.not_ge
    (hn ⟨(a,b,a+b),⟨gcd,by linarith,hb,fa,fb,fc,rfl⟩,rfl⟩)

end
end ExactFlickerTheorem.Research.PegBoardErdos939And961
