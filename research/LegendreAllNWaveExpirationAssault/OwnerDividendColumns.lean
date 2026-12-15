import PureOwnerFold
import StablePrimeRanks
import GatedColumn
import OwnerPairs
import PrimePulseGenerator.FactorialPrimorialGeneratorSource
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset


open PrimePulseGenerator.FactorialPrimorialGeneratorSource


/-- The reference has one cell per eligible cofactor d. Cell 1 is the target. -/
def properColumns (N z : ℕ) :=
  (Icc 2 N).filter (fun d => d.Coprime (primorialUpTo z))

def columnOwners (N z d : ℕ) :=
  (pureOwners N z).filter (fun v => d ∣ v.2+1)

def properFaces (N z : ℕ) (v : ℕ × ℕ) :=
  (properColumns N z).filter (fun d => d ∣ v.2+1)

theorem proper_column_limit {N z : ℕ} (hz : z ≤ N) (d : ℕ) :
    (columnOwners N z d).card ≤ (gatedColumn (N*N) (2*N) (primorialUpTo z) d).card := by
  apply card_le_card_of_injOn pairAddress
  · intro v hv
    obtain ⟨he,hd⟩ := mem_filter.mp hv
    obtain ⟨h,hc⟩ := mem_filter.mp (mem_sdiff.mp he).1
    obtain ⟨hp,hq,_,_,hl,hu⟩ := paid_pair_spec h
    have h2 := hq.coprime_iff_not_dvd.mpr (mt (prime_dvd_primorialUpTo_iff hq).mp
      (hz.trans_lt hp).not_ge)
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hl,hu⟩,Nat.coprime_mul_iff_left.mpr ⟨h2,hc⟩,
      dvd_mul_of_dvd_right hd _⟩
  exact (paid_address_unique N).mono
    (fun _ h => (mem_filter.mp (mem_sdiff.mp (mem_filter.mp h).1).1).1)

theorem short_faces_proper {N z : ℕ} {v : ℕ × ℕ} (hv : v ∈ pureOwners N z) :
    (shortFaces v).erase 1 ⊆ properFaces N z v := by
  obtain ⟨he,hc⟩ := mem_filter.mp (mem_sdiff.mp hv).1
  intro d hd
  obtain ⟨hne,hd⟩ := mem_erase.mp hd
  have hh := (mem_filter.mp hd).1
  have h1 := Nat.dvd_of_mem_divisors hh
  have h2 : 1 < d := lt_of_le_of_ne (Nat.pos_of_mem_divisors hh) (Ne.symm hne)
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨h2,
    (Nat.le_of_dvd (Nat.succ_pos _) h1).trans (paid_pair_spec he).2.2.2.1⟩,
    hc.of_dvd_left h1⟩,h1⟩

theorem short_face_limit {N z : ℕ} {v : ℕ × ℕ} (hv : v ∈ pureOwners N z)
    {d : ℕ} (hd : d ∈ shortFaces v) : d ≤ N.sqrt :=
  (mem_filter.mp hd).2.trans (Nat.sqrt_le_sqrt
    (paid_pair_spec (mem_filter.mp (mem_sdiff.mp hv).1).1).2.2.2.1)

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
