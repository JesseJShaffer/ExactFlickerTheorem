import Goldbach.Research.LegendreReciprocalBands.ReciprocalPowerSplit
import LegendreClosure.KRootReciprocalTower

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open CubicRSCTrapezoidGrammar LegendreClosure.KRootReciprocalTower

variable {k i j n x p h g a e f : ℕ}

theorem earlier_peeled_source (hk : IsKLike k x) (hi : i < k) (hj : j ≤ i) :
    peelPrime x j ≤ peelPrime x i := by
  induction i,hj using Nat.le_induction with
  | base => exact le_rfl
  | succ i _ ih => exact (ih (by linarith)).trans (peelPrime_monotone hk hi)

/-- The natural split is a product of the first i factors against the entire
    remaining cofactor. Every occurrence has an index, including repeats. -/
theorem ordered_peel_envelope (hk : IsKLike k x) (hi : i < k) :
    let D := peelPrefixProd x i
    let U := peelCofactor x i
    let p := peelPrime x i
    D * U = x ∧ D ≤ p^i ∧ p^(k-i) ≤ U ∧ D^k ≤ x^i ∧ x^(k-i) ≤ U^k := by
  have hm := (peelCofactor_bigOmega_sub hk hi.le).2.2
  have ht : peelPrefixProd x i ≤ (peelPrime x i)^i := by
    have hd : ∀ u ∈ peelPrimeList x i, u ≤ peelPrime x i := by
      intro u hu
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hu
      exact earlier_peeled_source hk hi (List.mem_range.mp hj).le
    simpa only [peelPrefixProd,peelPrimeList,List.length_map,List.length_range] using
      List.prod_le_pow_length _ _ hd
  have hb := (kRoot_peel_step_bounds hk hi).1
  have hc : (peelPrefixProd x i)^(k-i) ≤ (peelCofactor x i)^i := calc
    _ ≤ ((peelPrime x i)^i)^(k-i) := Nat.pow_le_pow_left ht _
    _ = ((peelPrime x i)^(k-i))^i := by rw [←pow_mul,mul_comm i,pow_mul]
    _ ≤ _ := Nat.pow_le_pow_left hb _
  have hs := Nat.add_sub_of_le hi.le
  refine ⟨hm,ht,hb,?_,?_⟩
  · calc
      _ = (peelPrefixProd x i)^i * (peelPrefixProd x i)^(k-i) := by rw [←pow_add,hs]
      _ ≤ (peelPrefixProd x i)^i * (peelCofactor x i)^i := Nat.mul_le_mul_left _ hc
      _ = x^i := by rw [←mul_pow,hm]
  · calc
      _ = (peelPrefixProd x i)^(k-i) * (peelCofactor x i)^(k-i) := by rw [←mul_pow,hm]
      _ ≤ (peelCofactor x i)^i * (peelCofactor x i)^(k-i) := Nat.mul_le_mul_right _ hc
      _ = _ := by rw [←pow_add,hs]

theorem individual_root_test (hp : 0 < p) :
    p^(k+1) ≤ p*x ↔ p^k ≤ x := by
  rw [pow_succ',Nat.mul_le_mul_left_iff hp]

/-- Sharp transfer to the other branch of a short product. -/
theorem short_branch_power (hb : h*g ≤ n) (hs : i ≤ k)
    (hg : n^i < g^k) (hn : 0 < n) : h^k < n^(k-i) := by
  by_contra! he
  have hh := Nat.mul_lt_mul_of_pos_left hg (pow_pos hn (k-i))
  rw [←pow_add,Nat.sub_add_cancel hs] at hh
  exact hh.not_ge ((Nat.mul_le_mul_right _ he).trans
    (by rw [←mul_pow]; exact Nat.pow_le_pow_left hb k))

theorem smaller_pair_fourth_root (ha : h*g ≤ a) (hg : g ≤ h) :
    g^4 ≤ a*(h*g) := by
  have he : g^2 ≤ h*g := by rw [sq]; exact Nat.mul_le_mul_right _ hg
  calc
    _ = g^2*g^2 := by ring
    _ ≤ _ := Nat.mul_le_mul (he.trans ha) he

theorem exterior_middle_cubic (hx : a*(h*g) ∈ shellSet n) (hn : 0 < n)
    (ha : h*g ≤ a) (hg : n < g^3) : h^3 < n*n := by
  have ht : h*g ≤ n := by
    by_contra! he
    exact (ha.trans ((reciprocal_shell_cut hx).mpr he)).not_gt he
  simpa only [show 3-1=2 from rfl,sq] using
    short_branch_power ht (by norm_num : 1 ≤ 3) (by rw [pow_one]; exact hg) hn

theorem fourth_root_branches (hc : h*g ≤ e*f) (he : f ≤ e) (hg : g ≤ h)
    (hf : 0 < f) (hh : 0 < h) :
    g^4 ≤ (e*f)*(h*g) ∧ (e*f)*(h*g) ≤ e^4 ∧
    (h^4 ≤ (e*f)*(h*g) ↔ h^3 ≤ e*f*g) ∧
    ((e*f)*(h*g) ≤ f^4 ↔ e*(h*g) ≤ f^3) := by
  refine ⟨smaller_pair_fourth_root hc hg,?_,?_,?_⟩
  · have hs : e*f ≤ e^2 := by rw [sq]; exact Nat.mul_le_mul_left _ he
    exact (Nat.mul_le_mul hs (hc.trans hs)).trans_eq (by ring)
  · rw [show (e*f)*(h*g) = h*(e*f*g) by ring]
    exact individual_root_test hh
  rw [show (e*f)*(h*g) = f*(e*(h*g)) by ring,pow_succ',Nat.mul_le_mul_left_iff hf]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
