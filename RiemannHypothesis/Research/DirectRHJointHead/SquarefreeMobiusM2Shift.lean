module

public import RiemannHypothesis.Research.DirectRHJointHead.JointHeadReassociation
public import ExactSpecies.PrimeEX.RehydratingPrimeEx
public import FTDM_Orthogonal_WaveModulator.NewtonShadowBombEnergyAndFibGearBridge
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.DirectRHJointHead

@[expose] public section
open Finset ArithmeticFunction
open ExactSpecies.PrimeEX.DehydratingPrimeEx ExactSpecies.PrimeEX.RehydratingPrimeEx
open FTDM_Orthogonal_WaveModulator.NewtonShadowBombEnergyAndFibGearBridge

variable {R : Type*} [CommRing R] {m q Q : ℕ}

/-- All square-source addresses in a finite prefix. -/
def squareSources (q Q : ℕ) := (Icc 1 Q.sqrt).filter fun m => m^2 ∣ q

/-- In the Newton decomposition D T², the complete square bank is divisors(T).
D and T may share primes, as they do for a cube. -/
theorem square_source_iff (hq : 1 ≤ q) (hm : 1 ≤ m) :
    m^2 ∣ q ↔ m ∣ sqRootAmpNat q := by
  obtain ⟨he,hs,_⟩ := canonical_newton_DT2_and_recovery hq
  have ht : sqRootAmpNat q ≠ 0 := fun h => by
    rw [h,zero_pow (by norm_num : 2 ≠ 0),mul_zero] at he
    exact (Nat.ne_of_gt hq) he.symm
  constructor
  · intro h
    have hle := (Nat.factorization_le_iff_dvd (pow_ne_zero 2 (Nat.ne_of_gt hm))
      (Nat.ne_of_gt hq)).mpr h
    have hu : q.factorization = (sqFreeKernelNat q).factorization +
        2 • (sqRootAmpNat q).factorization := by
      calc
        _ = (sqFreeKernelNat q * sqRootAmpNat q ^ 2).factorization := congrArg _ he.symm
        _ = _ := by rw [Nat.factorization_mul hs.ne_zero (pow_ne_zero _ ht),Nat.factorization_pow]
    rw [hu,Nat.factorization_pow] at hle
    apply (Nat.factorization_le_iff_dvd (Nat.ne_of_gt hm) ht).mp
    intro p
    have hp := hle p
    simp only [Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul] at hp
    apply le_of_not_gt
    intro hn
    linarith [(Nat.squarefree_iff_factorization_le_one hs.ne_zero).mp hs p,
      Nat.succ_le_of_lt hn]
  · intro h
    exact (pow_dvd_pow_of_dvd h 2).trans (dvd_trans (dvd_mul_left (sqRootAmpNat q ^ 2) (sqFreeKernelNat q)) (dvd_of_eq he))

theorem squareSources_newton (hq : 1 ≤ q) (hQ : q ≤ Q) :
    squareSources q Q = (rehydrateS (dehydrateNat q) * rehydrateC (dehydrateNat q)).divisors := by
  change squareSources q Q = (sqRootAmpNat q).divisors
  have ht : sqRootAmpNat q ≠ 0 := by
    intro h
    have he := (canonical_newton_DT2_and_recovery hq).1
    rw [h,zero_pow (by norm_num : 2 ≠ 0),mul_zero] at he
    exact (Nat.ne_of_gt hq) he.symm
  ext m
  rw [squareSources,mem_filter,mem_Icc,Nat.mem_divisors]
  constructor
  · rintro ⟨⟨hm,_⟩,hd⟩
    exact ⟨(square_source_iff hq hm).mp hd,ht⟩
  · rintro ⟨hd,_⟩
    have hm := Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero ht)
    have hw := (square_source_iff hq hm).mpr hd
    exact ⟨⟨hm,Nat.le_sqrt.mpr (by rw [← sq]; exact (Nat.le_of_dvd hq hw).trans hQ)⟩,hw⟩

theorem square_source_sum (hq : 1 ≤ q) (hQ : q ≤ Q) :
    ∑ m ∈ squareSources q Q, moebius m = (moebius q)^2 := by
  rw [squareSources_newton hq hQ]
  change ∑ m ∈ (sqRootAmpNat q).divisors, moebius m = _
  rw [← coe_mul_zeta_apply, moebius_mul_coe_zeta,ArithmeticFunction.one_apply, moebius_sq]
  have he := (canonical_newton_DT2_and_recovery hq).1
  have hs : sqRootAmpNat q = 1 ↔ Squarefree q := by
    constructor
    · intro h
      rw [h,one_pow,mul_one] at he
      have hd := (canonical_newton_DT2_and_recovery hq).2.1
      rw [he] at hd
      exact hd
    · intro h
      apply Nat.isUnit_iff.mp
      apply h
      rw [← sq]
      exact dvd_trans (dvd_mul_left (sqRootAmpNat q ^ 2) (sqFreeKernelNat q)) (dvd_of_eq he)
  exact if_congr hs rfl rfl

theorem square_fibre_reindex (g : ℕ → R) (Q : ℕ) (hm : 0 < m) :
    ∑ q ∈ (Icc 1 Q).filter (fun q => m^2 ∣ q), g q =
      ∑ k ∈ Icc 1 (Q / m^2), g (m^2*k) := by
  have h : 0 < m^2 := pow_pos hm 2
  symm
  refine sum_bij' (fun k _ => m^2*k) (fun q _ => q/m^2) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · intro k hk
    obtain ⟨hk,hk'⟩ := mem_Icc.mp hk
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos h hk,
      by rw [mul_comm]; exact (Nat.le_div_iff_mul_le h).mp hk'⟩,dvd_mul_right _ _⟩
  · intro q hq
    obtain ⟨hx,hd⟩ := mem_filter.mp hq
    obtain ⟨hl,hu⟩ := mem_Icc.mp hx
    exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hl hd) h,Nat.div_le_div_right hu⟩
  · exact fun _ _ => Nat.mul_div_cancel_left _ h
  · exact fun _ hq => Nat.mul_div_cancel' (mem_filter.mp hq).2

/-- Rearrangement before using multiplicativity, valid also for a clipped weight. -/
theorem square_source_swap (g : ℕ → R) (Q : ℕ) :
    partialH (fun q => (moebius q ^ 2 : ℤ) • g q) Q =
      ∑ m ∈ Icc 1 Q.sqrt, moebius m • partialH (fun k => g (m^2*k)) (Q / m^2) := by
  unfold partialH
  calc
    _ = ∑ q ∈ Icc 1 Q, ∑ m ∈ Icc 1 Q.sqrt, if m^2 ∣ q then moebius m • g q else 0 := by
      refine sum_congr rfl fun q hq => ?_
      rw [← sum_filter, ← sum_smul]
      exact congrArg (fun w : ℤ => w • g q)
        (square_source_sum (mem_Icc.mp hq).1 (mem_Icc.mp hq).2).symm
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun m hm => ?_
      rw [← sum_filter, square_fibre_reindex _ Q (mem_Icc.mp hm).1, Finset.smul_sum]

def m2Term (f : ℕ → R) (Q m : ℕ) :=
  (moebius m : R) * f (m^2) * partialH f (Q / m^2)

/-- The shift needs multiplicativity only on positive inputs. -/
theorem sqFree_harmonicPartial_mobius_shift (f : ℕ → R)
    (hmul : ∀ a b, 0 < a → 0 < b → f (a*b) = f a * f b) (Q : ℕ) :
    partialH (fun q => (moebius q ^ 2 : ℤ) • f q) Q =
      ∑ m ∈ Icc 1 Q.sqrt, m2Term f Q m := by
  rw [square_source_swap]
  refine sum_congr rfl fun m hm => ?_
  rw [m2Term,zsmul_eq_mul,mul_assoc]
  apply congrArg
  rw [partialH,partialH,Finset.mul_sum]
  exact sum_congr rfl fun k hk => hmul _ _ (pow_pos (mem_Icc.mp hm).1 2) (mem_Icc.mp hk).1

theorem sqFree_m2_split (f : ℕ → R) (hone : f 1 = 1)
    (hmul : ∀ a b, 0 < a → 0 < b → f (a*b) = f a * f b) (Q : ℕ) :
    partialH (fun q => (moebius q ^ 2 : ℤ) • f q) Q =
      partialH f Q + ∑ m ∈ Icc 2 Q.sqrt, m2Term f Q m := by
  rw [sqFree_harmonicPartial_mobius_shift f hmul]
  cases Q with
  | zero => simp [partialH]
  | succ Q =>
    have h : 2 ≤ (Q+1).sqrt+1 := Nat.succ_le_succ (Nat.sqrt_pos.mpr (Nat.succ_pos Q))
    rw [← Ico_add_one_right_eq_Icc 1, ← Ico_add_one_right_eq_Icc 2,
      ← sum_Ico_consecutive (m2Term f (Q+1)) (show 1 ≤ 2 by norm_num) h,
      Nat.Ico_succ_singleton,sum_singleton]
    simp [m2Term,hone]

theorem subsaddle_cutoff (hm : 2 ≤ m) (Q : ℕ) : Q / m^2 ≤ Q / 4 :=
  Nat.div_le_div_left (Nat.pow_le_pow_left hm 2) (by norm_num)

end
end ExactFlickerTheorem.Research.DirectRHJointHead
