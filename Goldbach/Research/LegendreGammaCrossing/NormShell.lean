import Goldbach.Research.LegendreGammaCrossing.NormHead
import Goldbach.Research.LegendreGammaCrossing.NormRails
import Goldbach.Research.LegendreGammaCrossing.NormReturn
import Goldbach.Research.LegendreGammaCrossing.NormWindow
import Goldbach.Research.CubicRSC.CubeRootHeadTailSplit
import Goldbach.Research.CubicRSC.TrapezoidFactorBijection

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset CubicRSCTrapezoidGrammar
variable {N x s : ℕ}

theorem norm_shell_split (hx : x ∈ shellSet N) (hc : ¬x.Prime)
    (hU : N*N+2*N < (s+1)^3) (hh : isZRough s x) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ s < p ∧ p ≤ N ∧ N < q ∧ q < (s+1)^2 ∧ x = p*q := by
  obtain ⟨⟨p,q⟩,⟨hp,hq,hl,ho,rfl⟩,_⟩ := zRough_trapezoid_unique_split hU hx hh hc
  change s < p at hl
  change p < q at ho
  obtain ⟨lo,hi⟩ := mem_Ioc.mp hx
  change N*N < p*q at lo
  change p*q ≤ N*N+2*N at hi
  refine ⟨p,q,hp,hq,hl,?_,?_,?_,rfl⟩
  · by_contra! ht
    have h := Nat.mul_le_mul ht (Nat.le_trans ht ho.le)
    nlinarith
  · exact lt_of_not_ge fun h => lo.not_ge (Nat.mul_le_mul (ho.le.trans h) h)
  · exact lt_of_not_ge fun h => (hi.trans_lt hU).not_ge
      (by rw [pow_succ']; exact Nat.mul_le_mul hl h)

/-- All composite misses are the R11 by R11 corner. The two directions
use the same cut, even for the partner beyond the square horizon. -/
theorem dual_norm_miss_iff (hx : x ∈ shellSet N) (hc : ¬x.Prime)
    (hs : 4 ≤ s) (hU : N*N+2*N < (s+1)^3) :
    x.Coprime (bothNorms s) ↔ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ s < p ∧ p ≤ N ∧
      N < q ∧ q < (s+1)^2 ∧ p%12 = 11 ∧ q%12 = 11 ∧ x = p*q := by
  constructor
  · intro h
    obtain ⟨p,q,hp,hq,hl,h1,h2,hu,rfl⟩ :=
      norm_shell_split hx hc hU (norm_head_clear (Nat.coprime_mul_iff_right.mp h).1)
    exact ⟨p,q,hp,hq,hl,h1,h2,hu,
      (norm_head_inert hs h hp (dvd_mul_right _ _) ((h1.trans_lt h2).trans hu)).2,
      (norm_head_inert hs h hq (dvd_mul_left _ _) hu).2,rfl⟩
  · rintro ⟨p,q,hp,hq,hl,h1,h2,hu,a,b,rfl⟩
    have ho := h1.trans_lt h2
    exact Nat.coprime_mul_iff_left.mpr
      ⟨(norm_rail_read hp hs hl (ho.trans hu)).2.2.mpr a,
       (norm_rail_read hq hs (hl.trans ho) hu).2.2.mpr b⟩

theorem dual_norm_prime_iff (hx : x ∈ shellSet N) (hs : 4 ≤ s)
    (hU : N*N+2*N < (s+1)^3) (hl : 3*s^2 < x) (h1 : x%12 ≠ 1) :
    x.Coprime (bothNorms s) ↔ x.Prime := by
  refine ⟨fun h => ?_,fun hp => prime_escapes_both hp hl⟩
  by_contra hp
  obtain ⟨p,q,_,_,_,_,_,_,a,b,rfl⟩ := (dual_norm_miss_iff hx hp hs hU).mp h
  exact h1 (by rw [Nat.mul_mod,a,b])

theorem single_path_prime_iff (hx : x ∈ shellSet N) (hs : 4 ≤ s)
    (hU : N*N+2*N < (s+1)^3) (hl : 3*s^2 < x) :
    (x%4 = 3 → (x.Coprime (normRuler 0 s) ↔ x.Prime)) ∧
    (x%3 = 2 → (x.Coprime (normRuler 1 s) ↔ x.Prime)) := by
  have he {c : ℕ} (h : x.Coprime (normRuler c s)) (hn : ¬ x.Prime) :
      ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ s < p ∧ p < q ∧ q < (s+1)^2 ∧
        ¬p ∣ normRuler c s ∧ ¬q ∣ normRuler c s ∧ x = p*q := by
    obtain ⟨p,q,hp,hq,ha,h1,h2,hb,rfl⟩ := norm_shell_split hx hn hU (norm_head_clear h)
    obtain ⟨a,b⟩ := Nat.coprime_mul_iff_left.mp h
    exact ⟨p,q,hp,hq,ha,h1.trans_lt h2,hb,hp.coprime_iff_not_dvd.mp a,
      hq.coprime_iff_not_dvd.mp b,rfl⟩
  constructor
  · intro h4
    refine ⟨fun h => ?_,fun hp => prime_escapes_norm hp hl (by norm_num)⟩
    by_contra hn
    obtain ⟨p,q,hp,hq,ha,ho,hb,a,b,rfl⟩ := he h hn
    rw [norm_gaussian_iff hp (by linarith) ha (ho.trans hb)] at a
    rw [norm_gaussian_iff hq (by linarith) (ha.trans ho) hb] at b
    rw [Nat.mul_mod] at h4
    have hi := Nat.mod_lt p (show 0 < 4 by norm_num)
    have hj := Nat.mod_lt q (show 0 < 4 by norm_num)
    interval_cases p%4 <;> interval_cases q%4 <;> first | solve | norm_num at a | norm_num at b | norm_num at h4
  · intro h3
    refine ⟨fun h => ?_,fun hp => prime_escapes_norm hp hl le_rfl⟩
    by_contra hn
    obtain ⟨p,q,hp,hq,ha,ho,hb,a,b,rfl⟩ := he h hn
    rw [norm_eisenstein_iff hp (by linarith) ha (ho.trans hb)] at a
    rw [norm_eisenstein_iff hq (by linarith) (ha.trans ho) hb] at b
    rw [Nat.mul_mod] at h3
    have hi := Nat.mod_lt p (show 0 < 3 by norm_num)
    have hj := Nat.mod_lt q (show 0 < 3 by norm_num)
    interval_cases p%3 <;> interval_cases q%3 <;> first | solve | norm_num at a | norm_num at b | norm_num at h3

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
