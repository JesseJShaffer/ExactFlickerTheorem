import GatedColumn
import PureOwnerFold
import UnitColumnPacking
import StablePrimeRanks
import OwnerPairs
import PrimePulseGenerator.FactorialPrimorialGeneratorSource
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset


open PrimePulseGenerator.FactorialPrimorialGeneratorSource


theorem pure_row_placement {N z : ℕ} {v : ℕ × ℕ} (hv : v ∈ pureOwners N z)
    (hz : z ≤ N) (d : ℕ) (hd : d ∈ shortFaces v) :
    d-1 ∈ unitColumns (primorialUpTo z) N.sqrt ∧
      pairAddress v ∈ gatedColumn (N*N) (2*N) (primorialUpTo z) d := by
  obtain ⟨he,hc⟩ := mem_filter.mp (mem_sdiff.mp hv).1
  obtain ⟨hp,hq,_,ht,hl,hu⟩ := paid_pair_spec he
  obtain ⟨hd',hr⟩ := mem_filter.mp hd
  have H := Nat.dvd_of_mem_divisors hd'
  have h0 : 1 ≤ d := Nat.pos_of_mem_divisors hd'
  have h1 : d-1+1 = d := Nat.sub_add_cancel h0
  have h2 : v.1.Coprime (primorialUpTo z) :=
    hq.coprime_iff_not_dvd.mpr (mt (prime_dvd_primorialUpTo_iff hq).mp (hz.trans_lt hp).not_ge)
  refine ⟨mem_filter.mpr ⟨mem_range.mpr ?_,by rw [h1];exact hc.of_dvd_left H⟩,
    mem_filter.mpr ⟨mem_Ioc.mpr ⟨hl,hu⟩,Nat.coprime_mul_iff_left.mpr ⟨h2,hc⟩,
      dvd_mul_of_dvd_right H _⟩⟩
  have hu' : d ≤ N.sqrt := hr.trans (Nat.sqrt_le_sqrt ht)
  linarith only [h1,hu']

theorem short_face_column {N z d : ℕ} (hz : z ≤ N) :
    ((pureOwners N z).filter (fun v => d ∈ shortFaces v)).card ≤
      (gatedColumn (N*N) (2*N) (primorialUpTo z) d).card := by
  apply card_le_card_of_injOn pairAddress
  · intro v hv
    obtain ⟨he,hh⟩ := mem_filter.mp hv
    exact (pure_row_placement he hz d hh).2
  exact (paid_address_unique N).mono
    (fun _ h => (mem_filter.mp (mem_sdiff.mp (mem_filter.mp h).1).1).1)

theorem short_face_transpose {N z : ℕ} (hz : z ≤ N) :
    ∑ v ∈ pureOwners N z, (shortFaces v).card ≤
      ∑ i ∈ unitColumns (primorialUpTo z) N.sqrt,
        (gatedColumn (N*N) (2*N) (primorialUpTo z) (i+1)).card := by
  let I := unitColumns (primorialUpTo z) N.sqrt
  have he (v : ℕ × ℕ) (hv : v ∈ pureOwners N z) :
      (shortFaces v).card = ∑ i ∈ I, if i+1 ∈ shortFaces v then (1:ℕ) else 0 := by
    rw [sum_boole,Nat.cast_id]
    refine card_bij (fun d _ => d-1) ?_ ?_ ?_
    · intro d hd
      refine mem_filter.mpr ⟨(pure_row_placement hv hz d hd).1,?_⟩
      rwa [Nat.sub_add_cancel (Nat.pos_of_mem_divisors (mem_filter.mp hd).1)]
    · intro d hd e he h
      have hd' := Nat.sub_add_cancel (show 1 ≤ d from Nat.pos_of_mem_divisors (mem_filter.mp hd).1)
      have he' := Nat.sub_add_cancel (show 1 ≤ e from Nat.pos_of_mem_divisors (mem_filter.mp he).1)
      exact hd'.symm.trans ((congrArg (·+1) h).trans he')
    intro i hi
    exact ⟨i+1,(mem_filter.mp hi).2,by simp⟩
  rw [sum_congr rfl he,sum_comm]
  refine sum_le_sum fun i _ => ?_
  rw [sum_boole,Nat.cast_id]
  exact short_face_column hz

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
