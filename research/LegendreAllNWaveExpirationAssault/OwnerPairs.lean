import ColumnSupport
import EarlierLabelCells
import ChargedColumns
import OwnerPrice
import RulerTransfer
import PrimePulseGenerator.FactorialPrimorialGeneratorSource
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset

open PrimePulseGenerator.FactorialPrimorialGeneratorSource

def earlierPairs (N : ℕ) := ((columnLabels N) ×ˢ range N).filter fun a =>
  a.2 ∈ earlierCells N a.1

def ownerPairs (N : ℕ) := (earlierPairs N).filter fun a =>
  a.1 ∈ derivedGeneratorFinset ((N*N+2*N)/2)

def paidPair (N : ℕ) (a : ℕ → ℤ) (v : ℕ × ℕ) : ℤ :=
  (ownerPrice v.1:ℤ)*(heldTime N v.1 v.2*a (v.2+1))

def pairAddress (v : ℕ × ℕ) := v.1*(v.2+1)

def paidOwners (N : ℕ) (a : ℕ → ℤ) := ∑ v ∈ ownerPairs N, paidPair N a v

def pairGrid (N : ℕ) (a : ℕ → ℤ) :=
  29*∑ v ∈ earlierPairs N, (heldTime N v.1 v.2:ℤ)*a (v.2+1)

theorem owner_split (N : ℕ) (a : ℕ → ℤ) :
    earlierBill N a = paidOwners N a - pairGrid N a := by
  unfold paidOwners pairGrid ownerPairs
  rw [sum_filter,mul_sum,←sum_sub_distrib,earlierPairs,sum_filter,sum_product]
  refine sum_congr rfl fun p _ => ?_
  rw [earlierRead,earlierCells,sum_filter,mul_sum]
  refine sum_congr rfl fun i hi => ?_
  simp only [earlierCells,mem_filter,hi,true_and,paidPair]
  by_cases he : 0 < i ∧ p ∈ markedColumn (N*N) (2*N) (i+1)
  · rw [ite_eq_left he,ite_eq_left he,earlierToll,sub_mul,ite_mul,zero_mul]
  rw [ite_eq_right he,ite_eq_right he,mul_zero]

theorem paid_pair_spec {N : ℕ} {v : ℕ × ℕ} (hv : v ∈ ownerPairs N) :
    N < v.1 ∧ v.1.Prime ∧ 2 ≤ v.2+1 ∧ v.2+1 ≤ N ∧
      N*N < pairAddress v ∧ pairAddress v ≤ N*N+2*N := by
  obtain ⟨h,hp⟩ := mem_filter.mp hv
  obtain ⟨hb,hi⟩ := mem_filter.mp h
  obtain ⟨ht,hv⟩ := (mem_filter.mp hi).2
  have hm := mem_Ioc.mp hv
  refine ⟨label_lower (mem_product.mp hb).1,(mem_derivedGeneratorFinset_iff_prime.mp hp).2,
    by linarith,mem_range.mp (mem_product.mp hb).2,?_,?_⟩
  · exact (Nat.div_lt_iff_lt_mul (Nat.succ_pos _)).mp hm.1
  exact (Nat.le_div_iff_mul_le (Nat.succ_pos _)).mp hm.2

theorem paid_address_unique (N : ℕ) : Set.InjOn pairAddress (ownerPairs N) := by
  intro v hv w hw he
  obtain ⟨hl,hp,_,_,_,_⟩ := paid_pair_spec hv
  obtain ⟨_,hq,_,hr,_,_⟩ := paid_pair_spec hw
  have hd : v.1 ∣ pairAddress w := he ▸ (show v.1 ∣ pairAddress v from dvd_mul_right _ _)
  have hpq : v.1 = w.1 := (Nat.prime_dvd_prime_iff_eq hp hq).mp
    ((hp.dvd_mul.mp hd).resolve_right fun h => (hr.trans_lt hl).not_ge
      (Nat.le_of_dvd (Nat.succ_pos _) h))
  rw [pairAddress,pairAddress,hpq] at he
  exact Prod.ext hpq (Nat.succ.inj (Nat.eq_of_mul_eq_mul_left hq.pos he))

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
