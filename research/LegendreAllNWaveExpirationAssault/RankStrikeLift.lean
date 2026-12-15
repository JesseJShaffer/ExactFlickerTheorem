import CofactorRankWitness
import TowerSquareWeights
import OwnerPairs
import VerticalPowerTail
import Topologies.Domains.ExactExponentDomains_PrimeEx
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset


open Topologies.Domains.ExactExponentDomains_PrimeEx

def rankedPairs (N m : ℕ) := (ownerPairs N).filter fun v => m ≤ (v.2+1).minFac

def rankStrikes (N m d b : ℕ) := (rankedPairs N m).filter fun v => d^2*b ∣ v.2+1

theorem ranked_in_owner {N m : ℕ} : rankedPairs N m ⊆ ownerPairs N := filter_subset _ _

theorem rank_strike_cap {d b : ℕ} (hd : 0 < d) (hb : 0 < b) (N m : ℕ) :
    d^2*b*(rankStrikes N m d b).card ≤ 3*N := by
  have hs : rankStrikes N m d b ⊆ ownerPairs N := (filter_subset _ _).trans ranked_in_owner
  have he : (rankStrikes N m d b).image pairAddress ⊆ priorTower N (d^2*b) 1 := by
    intro x hx
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
    obtain ⟨_,_,_,hh,hl,hu⟩ := paid_pair_spec (hs hv)
    have h := (mem_filter.mp hv).2
    rw [priorTower,pow_one,ite_eq_left ((Nat.le_of_dvd (Nat.succ_pos _) h).trans hh)]
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hl,hu⟩,h.trans (dvd_mul_left _ _)⟩
  rw [←card_image_of_injOn ((paid_address_unique N).mono hs)]
  have hp := priorTower_cap (N:=N) (e:=1) (show 0 < d^2*b by positivity)
  rw [pow_one] at hp
  exact (Nat.mul_le_mul_left _ (card_le_card he)).trans hp

theorem rank_cost_cover {v : ℕ × ℕ} {N m : ℕ} (hv : v ∈ rankedPairs N m) :
    2^bigOmega (v.2+1) ≤ ∑ d ∈ liftedRoots N m,
      ∑ b ∈ Icc 1 N, if v ∈ rankStrikes N m d b then 4^bigOmega d else 0 := by
  obtain ⟨_,_,_,hj,_,_⟩ := paid_pair_spec (ranked_in_owner hv)
  obtain ⟨d,a,hd,ha,he,_,h⟩ := cofactor_rank_witness (j:=v.2+1) (Nat.succ_pos v.2)
  have hdr : d ∣ v.2+1 := by rw [←he,pow_two]; exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  have hdl : d ∈ liftedRoots N m := by
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hd,(Nat.le_of_dvd (Nat.succ_pos _) hdr).trans hj⟩,?_⟩
    by_cases h1 : d=1
    · exact Or.inl h1
    exact Or.inr ((mem_filter.mp hv).2.trans (Nat.minFac_le_of_dvd
      (Nat.minFac_prime h1).two_le ((Nat.minFac_dvd d).trans hdr)))
  apply h.trans
  refine le_trans ?_ (single_le_sum (f:=fun d => ∑ b ∈ Icc 1 N,
      if v ∈ rankStrikes N m d b then 4^bigOmega d else 0) (fun _ _ => Nat.zero_le _) hdl)
  have hsb : a.divisors ⊆ Icc 1 N := by
    intro b hb
    have hba := Nat.dvd_of_mem_divisors hb
    have hav : a ∣ v.2+1 := he ▸ dvd_mul_left _ _
    exact mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hb,
      (Nat.le_of_dvd (Nat.succ_pos _) (hba.trans hav)).trans hj⟩
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsb (fun _ _ _ => Nat.zero_le _))
  rw [mul_comm,←smul_eq_mul,←sum_const]
  apply sum_le_sum
  intro b hb
  have hm : v ∈ rankStrikes N m d b := mem_filter.mpr ⟨hv, by
    rw [←he]
    exact Nat.mul_dvd_mul_left _ (Nat.dvd_of_mem_divisors hb)⟩
  rw [ite_eq_left hm]

theorem rank_strike_count (N m : ℕ) :
    (∑ v ∈ rankedPairs N m, 2^bigOmega (v.2+1)) ≤
    ∑ d ∈ liftedRoots N m, ∑ b ∈ Icc 1 N, 4^bigOmega d*(rankStrikes N m d b).card := by
  apply (sum_le_sum (fun _ h => rank_cost_cover h)).trans
  rw [sum_comm]
  apply sum_le_sum
  intro d _
  rw [sum_comm]
  refine sum_le_sum fun b _ => ?_
  rw [← sum_filter,sum_const,smul_eq_mul,mul_comm]
  exact Nat.mul_le_mul_left _ (card_le_card (fun _ h => (mem_filter.mp h).2))

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
