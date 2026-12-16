import PowerHalf
import PowerSubsets
import Goldbach.Research.LegendreBilateralRead.BilateralDigits

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset CubicRSCTrapezoidGrammar
open Topologies.Domains.ExactExponentDomains_PrimeEx
variable {N x d : ℕ} {S : Finset ℕ}

def cubePhase (N x p : ℕ) : ℤ :=
  if sourcePower x p ≤ gridRoot N then -1 else 1

def powerPhase (N x : ℕ) (S : Finset ℕ) := ∏ p ∈ S, cubePhase N x p
def shortPhase (N x : ℕ) := ∑ S ∈ shortPowers N x, powerPhase N x S
def lowPowers (N x : ℕ) :=
  (primeDivisorSupport x).filter fun p => sourcePower x p ≤ gridRoot N

/-- Each weight comes from the column d alone, including d = 1. -/
def phaseColumn (N d : ℕ) : ℤ := (-1)^(lowPowers N d).card
def powerContrast (N x : ℕ) := 1 - ∑ d ∈ unitaryDigits N x, phaseColumn N d

theorem whole_phase (N x : ℕ) : powerPhase N x (primeDivisorSupport x) = phaseColumn N x := by
  rw [phaseColumn,lowPowers,←prod_const,prod_filter]
  rfl

theorem phase_grid_read (hx : x ∈ shellSet N) :
    powerContrast N x = 1 - shortPhase N x := by
  unfold powerContrast shortPhase
  congr 1
  refine sum_bij' (fun d _ => primeDivisorSupport d) (fun S _ => sourceProduct x S)
    (fun _ h => (unitary_source hx h).1) (fun _ h => (unitary_address hx h).1)
    (fun _ h => (unitary_source hx h).2) (fun _ h => (unitary_address hx h).2) ?_
  intro d hd
  obtain ⟨hi,hc⟩ := mem_filter.mp hd
  obtain ⟨hp,_,dv⟩ := (placed_digit_iff hx).mp hi
  have hu := Nat.div_pos (Nat.le_of_dvd (Nat.zero_lt_of_lt (mem_Ioc.mp hx).1) dv) hp
  rw [←whole_phase]
  refine prod_congr rfl (fun p h => ?_)
  have he := whole_powers_read hp hu hc h
  rw [Nat.mul_div_cancel' dv] at he
  rw [cubePhase,cubePhase,he]

theorem phase_complement (N x : ℕ) (h : S ⊆ primeDivisorSupport x) :
    powerPhase N x (primeDivisorSupport x \ S) = phaseColumn N x * powerPhase N x S := by
  have hh : powerPhase N x S * powerPhase N x S = 1 := by
    rw [powerPhase,←prod_mul_distrib]
    refine prod_eq_one fun p _ => ?_
    rw [cubePhase]
    split <;> norm_num
  have he : powerPhase N x (primeDivisorSupport x \ S) * powerPhase N x S =
      phaseColumn N x := (prod_sdiff h).trans (whole_phase N x)
  rw [←he,mul_assoc,hh,mul_one]

theorem phase_hyperbola (hx : x ∈ shellSet N) :
    (1 + phaseColumn N x) * shortPhase N x =
      ∏ p ∈ primeDivisorSupport x, (1 + cubePhase N x p) := by
  have hl : phaseColumn N x * shortPhase N x =
      ∑ S ∈ longPowers N x, powerPhase N x S := by
    rw [shortPhase,mul_sum]
    let A := primeDivisorSupport x
    refine sum_bij' (fun S _ => A \ S) (fun S _ => A \ S) ?_ ?_ ?_ ?_ ?_
    · intro S hs
      obtain ⟨ha,hb⟩ := mem_filter.mp hs
      exact mem_filter.mpr ⟨mem_powerset.mpr sdiff_subset,
        (power_horizon hx (mem_powerset.mp ha)).mp hb⟩
    · intro S hs
      obtain ⟨ha,hb⟩ := mem_filter.mp hs
      refine mem_filter.mpr ⟨mem_powerset.mpr sdiff_subset,(power_horizon hx sdiff_subset).mpr ?_⟩
      rwa [Finset.sdiff_sdiff_eq_self (mem_powerset.mp ha)]
    · exact fun _ hs => Finset.sdiff_sdiff_eq_self (mem_powerset.mp (mem_filter.mp hs).1)
    · exact fun _ hs => Finset.sdiff_sdiff_eq_self (mem_powerset.mp (mem_filter.mp hs).1)
    exact fun _ hs => (phase_complement N x (mem_powerset.mp (mem_filter.mp hs).1)).symm
  rw [add_mul,one_mul,hl,prod_one_add]
  have hi := sum_filter_add_sum_filter_not (s:=(primeDivisorSupport x).powerset)
    (fun S => sourceProduct x S ≤ N) (powerPhase N x)
  simp only [not_le] at hi
  exact hi

theorem even_low_power_cancellation (hx : x ∈ shellSet N) (hp : (lowPowers N x).Nonempty)
    (he : Even (lowPowers N x).card) : powerContrast N x = 1 := by
  obtain ⟨p,hp⟩ := hp
  obtain ⟨hm,hh⟩ := mem_filter.mp hp
  have h := phase_hyperbola hx
  rw [prod_eq_zero hm (by simp [cubePhase,hh]),phaseColumn,he.neg_one_pow] at h
  rw [phase_grid_read hx]
  linarith only [h]

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
