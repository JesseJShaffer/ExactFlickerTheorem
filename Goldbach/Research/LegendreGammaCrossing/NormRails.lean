import Goldbach.Research.LegendreGammaCrossing.NormReturn
import Topologies.PrimeModularSignatures
import Goldbach.Research.ShiftedGammaPrimeRails.ShiftedGammaPrimeRails

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Topologies.PrimeModularSignatures ShiftedGammaPrimeRailsAndGoldbachBridge
variable {s p q : ℕ}

def bothNorms (s : ℕ) := normRuler 0 s * normRuler 1 s

theorem norm_rail_read (hp : p.Prime) (hs : 4 ≤ s) (hl : s < p)
    (hu : p < (s+1)^2) :
    (p ∣ normRuler 0 s ↔ p%12 = 1 ∨ p%12 = 5) ∧
    (p ∣ normRuler 1 s ↔ p%12 = 1 ∨ p%12 = 7) ∧
    (p.Coprime (bothNorms s) ↔ p%12 = 11) := by
  have h5 : 5 ≤ p := by linarith
  have h3 : 3 < p := by linarith
  have h := prime_mod_twelve_mem_unitRails hp h5
  simp only [mod12UnitRailsFinset,Finset.mem_insert,Finset.mem_singleton] at h
  simp only [bothNorms,hp.coprime_iff_not_dvd,hp.dvd_mul,
    norm_gaussian_iff hp h3 hl hu,norm_eisenstein_iff hp h3 hl hu,
    ← Nat.mod_mod_of_dvd p (by norm_num : 4 ∣ 12),
    ← Nat.mod_mod_of_dvd p (by norm_num : 3 ∣ 12)]
  rcases h with h | h | h | h <;> norm_num [h]

/-- In order, the two entries are the factors witnessed by the
Gaussian and Eisenstein products. Equal entries count one source. -/
def crossedRead (s x : ℕ) := (Nat.gcd x (normRuler 0 s),Nat.gcd x (normRuler 1 s))

theorem crossed_r11_read (hp : p.Prime) (hq : q.Prime) (hs : 4 ≤ s)
    (hl : s < p) (ho : p < q) (hu : q < (s+1)^2) (hx : (p*q)%12 = 11) :
    (p%12 = 1 ∧ q%12 = 11 ∧ crossedRead s (p*q) = (p,p)) ∨
    (p%12 = 11 ∧ q%12 = 1 ∧ crossedRead s (p*q) = (q,q)) ∨
    (p%12 = 5 ∧ q%12 = 7 ∧ crossedRead s (p*q) = (p,q)) ∨
    (p%12 = 7 ∧ q%12 = 5 ∧ crossedRead s (p*q) = (q,p)) := by
  obtain ⟨pg,pe,_⟩ := norm_rail_read hp hs hl (ho.trans hu)
  obtain ⟨qg,qe,_⟩ := norm_rail_read hq hs (hl.trans ho) hu
  have left {m : ℕ} (a : p ∣ m) (b : ¬q ∣ m) : Nat.gcd (p*q) m = p := by
    rw [mul_comm]
    exact Nat.gcd_mul_of_coprime_of_dvd (hq.coprime_iff_not_dvd.mpr b) a
  have right {m : ℕ} (a : ¬p ∣ m) (b : q ∣ m) : Nat.gcd (p*q) m = q :=
    Nat.gcd_mul_of_coprime_of_dvd (hp.coprime_iff_not_dvd.mpr a) b
  rcases (r11_semiprime_forced_gamma_split hp (by linarith) hq (by linarith) hx).1 with
    ⟨a,b⟩ | ⟨a,b⟩ | ⟨a,b⟩ | ⟨a,b⟩ <;>
      norm_num [a,b] at pg pe qg qe
  · exact Or.inl ⟨a,b,Prod.ext (left pg qg) (left pe qe)⟩
  · exact Or.inr (Or.inl ⟨a,b,Prod.ext (right pg qg) (right pe qe)⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨a,b,Prod.ext (left pg qg) (right pe qe)⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨a,b,Prod.ext (right pg qg) (left pe qe)⟩))

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
