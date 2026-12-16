import TrimTower
import PowerGuard
import LimitsAndBounds.GPFownershipRules

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
open Finset CubicRSCTrapezoidGrammar
variable {N x B A M y : ℕ}

open LimitsAndBounds.GPFownershipRules
variable {p k b : ℕ}

/-- One candidate per exponent, located without reading a prime label. -/
theorem shell_power_base (hk : 2 ≤ k) (hp : 1 ≤ p) (hx : p^k ∈ shellSet N) :
    p = irootExec (N*N+2*N) k := by
  obtain ⟨hl,hu⟩ := mem_Ioc.mp hx
  have h := le_trans (by norm_num : 1 ≤ 2) hk
  apply le_antisymm ((le_irootExec_iff h).mpr hu)
  apply le_of_not_gt
  intro hv
  have he : (p+1)^k ≤ N*N+2*N := (le_irootExec_iff h).mp hv
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hk
  have hg : N < p^(r+1) := by
    apply lt_of_not_ge
    intro hr
    have hc : p^(2+r) ≤ p^((r+1)+(r+1)) := Nat.pow_le_pow_right hp (by linarith)
    rw [pow_add _ (r+1)] at hc
    exact hl.not_ge (hc.trans (Nat.mul_self_le_mul_self hr))
  have hh := Nat.mul_le_mul_left ((p+1)^2) (Nat.pow_le_pow_left (Nat.le_succ p) r)
  rw [pow_add] at he hl hg
  nlinarith only [hl,he,hg,hh,Nat.zero_le (p^r)]

/-- The two sums are the interior and exterior cuts on the seventh-root carrier. -/
def tipAddress (N j : ℕ) :=
  ∑ m ∈ Ico 0 (irootExec (N*N+2*N) (2*j+1)), trimOdd j m

theorem tip_power (N j : ℕ) :
    tipAddress N j = irootExec (N*N+2*N) (2*j+1) ^ (2*j+1) := by
  have hs := (trim_power_layers j (Nat.zero_le (irootExec (N*N+2*N) (2*j+1)))).1
  rwa [zero_pow (Nat.succ_ne_zero _),add_zero] at hs

theorem isolated_power_tip (h1 : 1 ≤ b) (hx : x ∈ isolatedPowers N b) :
    ∃ j ∈ Ioc 0 (powerRungs N b), tipAddress N j = x := by
  obtain ⟨hp,_,hj,hv⟩ := isolated_power_rung h1 hx
  let j := Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec x x.minFac / 2
  refine ⟨j,hj,?_⟩
  have hk : 2 ≤ 2*j+1 := by unfold j; linarith only [(mem_Ioc.mp hj).1]
  have he := shell_power_base (N:=N) hk hp.pos
    (hv.symm ▸ (mem_filter.mp (mem_filter.mp hx).1).1 : x.minFac^(2*j+1) ∈ shellSet N)
  rw [tip_power,←he]
  exact hv

theorem seventh_tip_pair (hn : 30 ≤ N) (h1 : 1 ≤ b)
    (h7 : N*N+2*N < (b+1)^7) (hx : x ∈ isolatedPowers N b) :
    x = tipAddress N 1 ∨ x = tipAddress N 2 := by
  obtain ⟨j,hj,hv⟩ := isolated_power_tip h1 hx
  have hl : Nat.log (b+1) (N*N+2*N) ≤ 6 :=
    Nat.le_of_lt_succ (Nat.log_lt_of_lt_pow (by nlinarith) h7)
  have hr : powerRungs N b ≤ 2 :=
    (Nat.div_le_div_right (Nat.sub_le_sub_right hl 1) (c:=2)).trans (by norm_num)
  obtain ⟨ha,hc⟩ := mem_Ioc.mp hj
  rcases eq_or_ne j 1 with he|he
  · exact Or.inl (by rw [←he,hv])
  have he' : j = 2 := le_antisymm (hc.trans hr) (lt_of_le_of_ne (show 1 ≤ j from ha) he.symm)
  exact Or.inr (by rw [←he',hv])

end ExactFlickerTheorem.Research.LegendreAllNWaveExpirationAssault
