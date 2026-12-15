import CofactorRankWitness
import TowerSquareWeights
import ExponentialOwnerRank
import RootMassHorizon
import Topologies.Domains.ExactExponentDomains_PrimeEx
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset


open Topologies.Domains.ExactExponentDomains_PrimeEx

def splitPrice (d b j : ℕ) : ℚ :=
  if d^2*b ∣ j then (4:ℚ)^bigOmega d / j else 0

theorem binary_grid_cover {N j : ℕ} (hj : j ∈ Icc 1 N) :
    (2:ℚ)^bigOmega j / j ≤
    ∑ d ∈ liftedRoots N 2, ∑ b ∈ Icc 1 N, splitPrice d b j := by
  obtain ⟨hp,hu⟩ := mem_Icc.mp hj
  obtain ⟨d,a,hd,ha,he,_,h⟩ := cofactor_rank_witness (j:=j) hp
  have hdr : d ∣ j := by rw [←he,pow_two]; exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  have hdl : d ∈ liftedRoots N 2 := by
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hd,(Nat.le_of_dvd hp hdr).trans hu⟩,?_⟩
    by_cases h1 : d=1
    · exact Or.inl h1
    exact Or.inr (Nat.minFac_prime h1).two_le
  have nn (u v : ℕ) : 0 ≤ splitPrice u v j := by
    unfold splitPrice
    split <;> positivity
  refine le_trans ?_ (single_le_sum (f:=fun d => ∑ b ∈ Icc 1 N, splitPrice d b j)
    (fun _ _ => sum_nonneg fun _ _ => nn _ _) hdl)
  have hsb : a.divisors ⊆ Icc 1 N := by
    intro b hb
    have hav : a ∣ j := he ▸ dvd_mul_left _ _
    exact mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hb,
      (Nat.le_of_dvd hp ((Nat.dvd_of_mem_divisors hb).trans hav)).trans hu⟩
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsb (fun _ _ _ => nn _ _))
  have hs : ∑ b ∈ a.divisors, splitPrice d b j =
      ∑ _b ∈ a.divisors, (4:ℚ)^bigOmega d/j := by
    refine sum_congr rfl fun b hb => ?_
    rw [splitPrice,ite_eq_left (by rw [←he];exact Nat.mul_dvd_mul_left _ (Nat.dvd_of_mem_divisors hb))]
  rw [hs,sum_const,nsmul_eq_mul,←mul_div_assoc,mul_comm (a.divisors.card:ℚ)]
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (by positivity)

theorem grid_price_sum {N k d b : ℕ} (hn : N < 2^k) (hd : 0 < d) (hb : 0 < b) :
    ∑ j ∈ Icc 1 N, splitPrice d b j ≤ squareCost d*(1/b)*k := by
  let m := d^2*b
  have hm : 0 < m := by unfold m;positivity
  let S := (Icc 1 N).filter (m ∣ ·)
  have hh (j : ℕ) (hj : j ∈ S) : m*(j/m)=j := Nat.mul_div_cancel' (mem_filter.mp hj).2
  have hl : 0 ≤ squareCost d*(1/b) := mul_nonneg (squareCost_nonneg _) (by positivity)
  apply le_trans _ (mul_le_mul_of_nonneg_left (divisor_octaves hn) hl)
  simp only [splitPrice,←sum_filter,mul_sum]
  refine sum_le_sum_of_injOn (s:=S) (fun j => j/m) ?_ ?_ ?_ ?_
  · intro i hi j hj h
    exact (hh i hi).symm.trans ((congrArg (m*·) h).trans (hh j hj))
  · intro a ha
    obtain ⟨j,hj,rfl⟩ := mem_image.mp ha
    obtain ⟨h,hv⟩ := mem_filter.mp hj
    obtain ⟨hp,hu⟩ := mem_Icc.mp h
    exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hp hv) hm,(Nat.div_le_self _ _).trans hu⟩
  · intro j hj
    have he : (d:ℚ)^2*b*↑(j/m) = j := by exact_mod_cast hh j hj
    change (4:ℚ)^bigOmega d/j ≤ squareCost d*(1/b)*(1/↑(j/m))
    rw [squareCost,←he]
    exact le_of_eq (by ring)
  · exact fun _ _ _ => mul_nonneg hl (by positivity)

theorem harmonic_grid_rank {N k : ℕ} (hn : N < 2^k) :
    ∑ j ∈ Icc 1 N, (2:ℚ)^bigOmega j / j ≤ 6*(k:ℚ)^3 := by
  apply (sum_le_sum fun _ hj => binary_grid_cover hj).trans
  rw [sum_comm]
  have h : rootMass N 2*(k:ℚ)*k ≤ 6*(k:ℚ)^3 :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (full_rootMass hn)
      (by positivity)) (by positivity)).trans (le_of_eq (by ring))
  refine le_trans ?_ h
  rw [rootMass,sum_mul,sum_mul]
  refine sum_le_sum fun d hd => ?_
  have hd1 := (mem_Icc.mp (mem_filter.mp hd).1).1
  rw [sum_comm]
  have hb := mul_le_mul_of_nonneg_left (divisor_octaves hn) (squareCost_nonneg d)
  apply le_trans _ (mul_le_mul_of_nonneg_right hb (by positivity))
  rw [mul_sum,sum_mul]
  exact sum_le_sum fun _ h => grid_price_sum hn hd1 (mem_Icc.mp h).1

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
