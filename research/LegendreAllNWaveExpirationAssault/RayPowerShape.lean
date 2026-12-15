import PureOwnerFold
import TerminalRays
import RayCleanup
import RayDisplacements
import RemoteColumns
set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault

open Finset

def retainedRays (N z D j : ℕ) (v : ℕ × ℕ) :=
  ((terminalRays N z D j).erase v).filter fun w =>
    rayDist v w ∉ setAside (rayRange N j) z j


theorem square_on_displacement {j t d : ℕ} (hs : Squarefree j) (hc : j.Coprime t)
    (h : d^2 ∣ t*j) : d^2 ∣ t := by
  have h0 : d.Coprime j := by
    apply Nat.coprime_of_dvd
    intro p hp hd hj
    have hn : ¬p ∣ t := fun ht => Nat.not_coprime_of_dvd_of_dvd hp.one_lt hj ht hc
    have hh := ((hp.coprime_iff_not_dvd.mpr hn).pow_left 2).dvd_of_dvd_mul_left
      ((pow_dvd_pow_of_dvd hd 2).trans h)
    exact (Nat.squarefree_iff_prime_squarefree.mp hs) p hp (by simpa only [pow_two] using hh)
  exact (h0.pow_left 2).dvd_of_dvd_mul_right h

/-- Read both translated addresses through their shared cofactor. -/
theorem retained_shape {N z D j : ℕ} {v w : ℕ × ℕ} (hz : 0 < z)
    (hv : v ∈ terminalRays N z D j) (hw : w ∈ retainedRays N z D j v) :
    let t := rayDist v w
    2*N ≤ t*j*z ∧ t*j < 2*N ∧ j.Coprime t ∧ ∀ d > z.sqrt, ¬d^2 ∣ t*j := by
  intro t
  obtain ⟨ha,he⟩ := mem_filter.mp hw
  obtain ⟨hne,hw'⟩ := mem_erase.mp ha
  have hh := (mem_filter.mp hv).2
  have hj : 0 < j := hh ▸ Nat.succ_pos _
  have hi : v.1 ≠ w.1 := fun h => hne (ray_owner_injective N z D j hv hw' h).symm
  have hg : 0 < t ∧ t*j < 2*N := by
    unfold t
    rcases lt_or_gt_of_ne hi with h|h
    · rw [ray_dist_le h.le]
      exact ⟨Nat.sub_pos_of_lt h,ray_difference_limit hw' hv⟩
    rw [ray_dist_ge h.le]
    exact ⟨Nat.sub_pos_of_lt h,ray_difference_limit hv hw'⟩
  obtain ⟨hl,hp,hd⟩ := kept_difference_spec hj hg.1 hg.2 he hz
  have hct : j.Coprime t := Nat.coprime_of_dvd fun p hq hu =>
    hp p (Nat.mem_primeFactors.mpr ⟨hq,hu,hj.ne'⟩)
  have hs : Squarefree j := hh ▸ pure_column_sqfree (mem_filter.mp (mem_filter.mp hv).1).1
  exact ⟨hl,hg.2,hct,fun d hdd h => hd d hdd (square_on_displacement hs hct h)⟩

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
