import LegendreClosure.KorialFTDMFilterBank
import LimitsAndBounds.PrimeGaps.LiftedQuotientGeodesAndT5Recurrence

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset LegendreClosure.KorialFTDMFilterBank
open LimitsAndBounds.PrimeGaps.LiftedQuotientGeodesAndT5Recurrence

def strikeOn (A : Finset ℕ) (p : ℕ) := A.filter (p ∣ ·)
def afterStrike (A : Finset ℕ) (p : ℕ) := A.filter (fun x => ¬ p ∣ x)
def strikeMass (f : ℕ → ℤ) (A : Finset ℕ) (p : ℕ) := ∑ x ∈ strikeOn A p, f x
def compensation (f : ℕ → ℤ) (A : Finset ℕ) (q : ℕ) :=
  (∑ x ∈ A, f x) - (q:ℤ) * strikeMass f A q

variable (f : ℕ → ℤ) (A : Finset ℕ) {p q : ℕ}

theorem compensation_channel (q : ℕ) :
    compensation f A q = ∑ x ∈ A, -(wOrthZ q x) * f x := by
  rw [compensation,strikeMass,strikeOn,sum_filter,mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [wOrthZ_eq_ite_dvd]
  split <;> ring

theorem strike_partition (p : ℕ) :
    strikeMass f A p + (∑ x ∈ afterStrike A p, f x) = ∑ x ∈ A, f x :=
  sum_filter_add_sum_filter_not A (p ∣ ·) f

theorem strike_lift (h : p.Coprime q) :
    strikeOn (strikeOn A q) p = strikeOn A (p*q) := by
  ext x
  simp only [strikeOn,mem_filter]
  exact ⟨fun a => ⟨a.1.1,h.mul_dvd_of_dvd_of_dvd a.2 a.1.2⟩,
    fun a => ⟨⟨a.1,(dvd_mul_left q p).trans a.2⟩,(dvd_mul_right p q).trans a.2⟩⟩

theorem strike_cost_step (h : p.Coprime q) :
    strikeMass f (afterStrike A p) q + strikeMass f A (p*q) = strikeMass f A q := by
  have he : strikeOn (afterStrike A p) q = afterStrike (strikeOn A q) p := by
    ext x
    simp only [strikeOn,afterStrike,mem_filter,and_comm,and_left_comm]
  unfold strikeMass
  rw [he,←strike_lift A h,add_comm]
  exact strike_partition f (strikeOn A q) p

/-- The addresses of both projections, including the signs, are held fixed. -/
theorem compensation_step (h : p.Coprime q) :
    compensation f (afterStrike A p) q =
      compensation f A q + (q:ℤ) * strikeMass f A (p*q) - strikeMass f A p := by
  unfold compensation
  rw [←strike_cost_step f A h,←strike_partition f A p]
  ring

theorem rebound_exact (hq : 1 < q) :
    (q:ℚ) / ((q:ℚ)-1) * ((∑ x ∈ afterStrike A q, f x) : ℤ) -
      ((∑ x ∈ A, f x) : ℤ) = (compensation f A q : ℚ) / ((q:ℚ)-1) := by
  have hn : (1:ℚ) < q := by exact_mod_cast hq
  have he : (q:ℚ)-1 ≠ 0 := sub_ne_zero.mpr hn.ne'
  rw [compensation,←strike_partition f A q]
  push_cast
  field_simp
  ring

/-- The square phase is shared. A strike digit is carried only after the
    previous lower digit and the physical offset close exactly. -/
theorem square_strike_carry {N a : ℕ} (hp : 0 < p) (hq : 0 < q) :
    p*q ∣ N*N+a ↔
      (N*N%p + p*(N*N/p%q) + a) % (p*q) = 0 := by
  let L := N*N
  have h := (lifted_quotient_remainder_identity L p q hp hq).1
  rw [mul_comm q p] at h
  rw [Nat.dvd_iff_mod_eq_zero]
  change (L+a) % (p*q) = 0 ↔ _
  conv_lhs => lhs; lhs; lhs; rw [←h]
  rw [add_assoc, Nat.mul_add_mod_self_left]

theorem strike_phase_read (N p q : ℕ) (hp : 0 < p) (hq : 0 < q)
    (h : ∀ x ∈ A, N*N ≤ x) :
    strikeMass f A (p*q) =
      ∑ x ∈ A with (N*N%p + p*(N*N/p%q) + (x-N*N)) % (p*q) = 0, f x := by
  unfold strikeMass strikeOn
  apply sum_congr _ fun _ _ => rfl
  exact filter_congr fun x hx => by
    rw [←square_strike_carry hp hq,Nat.add_sub_of_le (h x hx)]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
