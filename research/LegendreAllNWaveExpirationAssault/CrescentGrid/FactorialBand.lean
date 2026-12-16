import Goldbach.limits.PureNDyadicPrimeSupply
import Goldbach.Research.LegendreReciprocalBands.ReciprocalRootWindows

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset Goldbach.limits.PureNDyadicPrimeSupply
variable {a r y p m s t : ℕ}

/-- Binary gluing of r copies of the length-a factorial ruler. -/
theorem factorial_gluing (a j : ℕ) :
    ∃ C : ℕ, (a * 2^j).factorial = C * a.factorial^(2^j) ∧ C ≤ (2^j)^(a * 2^j) := by
  induction j with
  | zero => exact ⟨1,by simp⟩
  | succ j ih =>
    obtain ⟨C,hC,hu⟩ := ih
    let m := a*2^j
    have he : a*2^(j+1) = 2*m := by simp only [m,pow_succ]; ring
    have hl : centralBinomial m * m.factorial * m.factorial = (2*m).factorial := by
      rw [centralBinomial,two_mul]
      exact Nat.add_choose_mul_factorial_mul_factorial m m
    refine ⟨centralBinomial m * C^2,?_,?_⟩
    · rw [he,←hl,show m.factorial = C * a.factorial ^ 2^j from hC,pow_succ 2 j, pow_mul]
      ring
    · calc
        _ ≤ 4^m * ((2^j)^m)^2 :=
          Nat.mul_le_mul (Nat.centralBinom_le_four_pow m) (Nat.pow_le_pow_left hu _)
        _ = (2^(j+1))^(a*2^(j+1)) := by
          rw [he,pow_succ 2 j,mul_pow,show (4:ℕ)=2^2 by rfl,←pow_mul,←pow_mul]
          rw [Nat.mul_comm m 2,Nat.mul_comm]

theorem prime_leaves_packet (hp : p.Prime) (ha : a < p) :
    p.Coprime a.factorial := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Nat.factorial_succ,Nat.coprime_mul_iff_right]
    exact ⟨hp.coprime_iff_not_dvd.mpr (fun h => ha.not_ge (Nat.le_of_dvd
      (Nat.succ_pos a) h)),ih ((Nat.lt_succ_self _).trans ha)⟩

theorem packet_digit (hp : p.Prime) (ha : a < p) {C : ℕ}
    (hC : m.factorial = C*a.factorial^r) :
    p^(m/p) ∣ C := by
  apply (((prime_leaves_packet hp ha).pow_right r).pow_left _).dvd_of_dvd_mul_right
  rw [←hC,hp.pow_dvd_iff_le_factorization (Nat.factorial_pos m).ne']
  rw [Nat.factorization_factorial hp (show Nat.log p m < Nat.log p m + 2 by linarith)]
  simpa using single_le_sum (f:=fun j => m / p^j) (fun _ _ => Nat.zero_le _)
    (show 1 ∈ Ico 1 (Nat.log p m+2) from mem_Ico.mpr ⟨le_rfl,by linarith⟩)

theorem packet_band_prod {C : ℕ} (hC : m.factorial = C*a.factorial^r)
    (B : Finset ℕ) (hB : B ⊆ gapPrimes a y) :
    (∏ p ∈ B, p^(m/p)) ∣ C := by
  induction B using Finset.induction_on with
  | empty => simp
  | @insert p B hp ih =>
    obtain ⟨hi,hq⟩ := mem_filter.mp (hB (mem_insert_self p B))
    have hb := (insert_subset_iff.mp hB).2
    rw [prod_insert hp]
    refine Nat.Coprime.mul_dvd_of_dvd_of_dvd ?_
      (packet_digit hq (mem_Ioc.mp hi).1 hC) (ih hb)
    refine Nat.coprime_prod_right_iff.mpr fun q hl => ?_
    exact (((Nat.coprime_primes hq (mem_filter.mp (hb hl)).2).mpr
      (fun h => hp (h.symm ▸ hl))).pow_right _).pow_left _

theorem factorial_band_payment (ha : 1 ≤ a) {j : ℕ} (h : (2^j)^t ≤ (a+1)^s) :
    (∑ p ∈ gapPrimes a y, (a*2^j)/p)*t ≤ (a*2^j)*s := by
  obtain ⟨C,hC,hu⟩ := factorial_gluing a j
  have hp : 0 < C := Nat.pos_of_mul_pos_right (hC ▸ Nat.factorial_pos _ : 0 < C*a.factorial^2^j)
  have hk : (a+1)^(∑ p ∈ gapPrimes a y, (a*2^j)/p) ≤ (2^j)^(a*2^j) := by
    rw [←prod_pow_eq_pow_sum]
    exact (prod_le_prod (fun p hm => Nat.pow_le_pow_left
      (show a+1 ≤ p from (mem_Ioc.mp (mem_filter.mp hm).1).1) _)).trans
        ((Nat.le_of_dvd hp (packet_band_prod hC (gapPrimes a y) (Subset.refl _))).trans hu)
  apply (Nat.pow_le_pow_iff_right (show 1 < a+1 by linarith)).mp
  rw [pow_mul,Nat.mul_comm _ s,pow_mul]
  refine (Nat.pow_le_pow_left hk t).trans ?_
  rw [←pow_mul,Nat.mul_comm,pow_mul]
  exact Nat.pow_le_pow_left h _

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
