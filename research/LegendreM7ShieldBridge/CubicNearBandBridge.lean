module

public import Goldbach.Research.JhObstruction.JhM6Split
public import Goldbach.Research.JhObstruction.JhHeadSteps
public import Goldbach.Research.JhObstruction.JhReciprocal
public import Goldbach.Research.CubicRSC.TrapezoidFactorBijection
public import Goldbach.Research.CubicRSC.NearSqrtSliceWidening
public import Goldbach.Research.PowerBitmapClock.StaticValuationBitmap
public import Goldbach.Research.PowerBitmapClock.BitmapClockSynthesis
public import Goldbach.Research.PowerBitmapClock.TwoHandSpeciesClock
public import Topologies.FiveUP_WaveShear_Quotient_CRT_BridgeGuard
public import Topologies.Domains.ExactExponentDomains_PrimeEx

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.LegendreM7

@[expose] public section

open Finset FirstWave CubicRSCTrapezoidGrammar PowerBitmapAndBackfillClock
open Topologies.FiveUP_WaveShear_Quotient_CRT_BridgeGuard
open Topologies.Domains.ExactExponentDomains_PrimeEx

variable {N W p u t h y : ℕ}

/-- A column is clipped at the two actual squares before testing parity. -/
theorem near_column (hW : 2 ∣ W) (hp : 1 < p) (hx : p*u ∈ unitShell W N)
    (hn : u < 2*p) : u ∈ oddColumn N p ∧ (oddColumn N p).card ≤ 2 := by
  obtain ⟨hs,hc⟩ := mem_filter.mp hx
  obtain ⟨hl,hr⟩ := mem_Ioc.mp hs
  have ht : N < 2*p := by
    by_contra! he
    nlinarith [Nat.mul_self_le_mul_self he,Nat.mul_lt_mul_of_pos_left hn (by linarith : 0 < p)]
  have ho := Nat.coprime_two_right.mp ((Nat.coprime_mul_iff_left.mp hc).2.of_dvd_right hW)
  have hh : 0 < p := by linarith
  exact ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨(Nat.div_lt_iff_lt_mul hh).mpr (by rwa [mul_comm u]),
    (Nat.le_div_iff_mul_le hh).mpr (by rwa [mul_comm u])⟩,Nat.odd_iff.mp ho⟩,
    oddColumn_at_most_two ht⟩

theorem near_no_debit (hn : u < 2*p) (hu : u ∈ splitBank W t h p y) :
    u ∈ pairBank W t h p := by
  by_contra hb
  have he := mem_sdiff.mpr ⟨hu,hb⟩
  rw [split_no_near_leaks] at he
  exact hn.not_ge (mem_filter.mp he).2

/-- A separate square anchor on the quotient is independent of the unit
    condition on the product. A forced repeat blocks both near tests. -/
theorem near_bitmap_exclusion (g : WaveShearQuotientWitness)
    (hb : g.u_cof ∈ cofactorBand g.A t h g.d) (hn : g.u_cof < 2*g.d)
    {a A j r : ℕ} (ha : a.Prime) (hr : 1 ≤ r) (hd : a^2 ∣ r) (hA : a^2 ∣ A)
    (hg : g.u_cof = j*A+r) :
    smallOmega g.u_cof < bigOmega g.u_cof ∧
    g.u_cof ∉ stepBank g.A t h g.d (nearHead g.d) ∧
    ∀ Y, g.u_cof ∉ splitBank g.A t h g.d Y := by
  have he := (static_vertical_excess ha hr ((depth_gate ha hr).mpr hd) hA j).1
  rw [←hg] at he
  have hnp : ¬g.u_cof.Prime := fun hh =>
    he.not_ge (Nat.sub_eq_zero_iff_le.mp ((clock_prime_iff _).mpr hh).1)
  exact ⟨he,fun hs => hnp ((near_square_horizon hb hn).mp hs),
    fun _ hs => hnp (mem_filter.mp (near_no_debit hn hs)).2⟩

/-- Every near hit has a single physical address and a common shear witness
    for the trapezoid and the M6 cofactor tests. -/
theorem cubic_near_band_bridge (hw : 1 ≤ W) (hW : 2 ∣ W) (hp : 1 < p)
    (hx : p*u ∈ unitShell W N) (hb : u ∈ cofactorBand W t h p) (hn : u < 2*p) :
    ∃ δ v : ℕ, ∃ g : WaveShearQuotientWitness,
      (δ,v) ∈ trapezoidPairs W N ∧ g.A = W ∧ g.d = p ∧ g.u_cof = u ∧
      W*g.t_wave + g.r_slot = p*u ∧ g.rem = 0 ∧
      g.d = N+δ-v ∧ g.u_cof = N+δ+v ∧
      3*v < N+δ ∧ 3*v ≠ N+δ ∧
      g.u_cof ∈ oddColumn N g.d ∧ (oddColumn N g.d).card ≤ 2 ∧
      (g.u_cof ∈ stepBank g.A t h g.d (nearHead g.d) ↔ g.u_cof.Prime) ∧
      (∀ Y, g.u_cof ∈ splitBank g.A t h g.d Y → g.u_cof ∈ pairBank g.A t h g.d) ∧
      (∀ a A j r : ℕ, a.Prime → 1 ≤ r → a^2 ∣ r → a^2 ∣ A → g.u_cof = j*A+r →
        smallOmega g.u_cof < bigOmega g.u_cof ∧
        g.u_cof ∉ stepBank g.A t h g.d (nearHead g.d) ∧
        ∀ Y, g.u_cof ∉ splitBank g.A t h g.d Y) := by
  have ht := (le_max_left _ _).trans (mem_Icc.mp hb).1
  have hf : (p,u) ∈ factorPairs W N := mem_factorPairs.mpr ⟨hx,hp,show p < u by linarith⟩
  obtain ⟨hs,_,_⟩ := encode_read hW hf
  have hm : encode N (p,u) ∈ trapezoidPairs W N := mem_image.mpr ⟨_,hf,rfl⟩
  generalize encode N (p,u) = b at hs hm
  obtain ⟨δ,v⟩ := b
  obtain ⟨g,ha,_,hd,hu,hz,_⟩ := placed_slice hw hW hm
  obtain ⟨h1,h2⟩ := (show N+δ-v = p ∧ N+δ+v = u from Prod.mk.inj hs)
  have hle : v ≤ N+δ := (Nat.lt_of_sub_pos (show 0 < N+δ-v by rw [h1]; linarith)).le
  have hl := (jh_near_alignment hle).1.mp (by rwa [h1,h2])
  have hc := near_column hW hp hx hn
  refine ⟨δ,v,g,hm,ha,hd.trans h1,hu.trans h2,?_,hz.1,hd,hu,hl,
    odd_near_boundary_excluded hW hm,?_,?_,?_,?_,?_⟩
  · rw [←ha]
    exact hz.2.trans (congrArg₂ (· * ·) (hd.trans h1) (hu.trans h2))
  · rw [hu,h2,hd,h1]; exact hc.1
  · rw [hd,h1]; exact hc.2
  · rw [ha,hu,h2,hd,h1]; exact near_square_horizon hb hn
  · rw [ha,hu,h2,hd,h1]; exact fun _ => near_no_debit hn
  · intro a A j r hprime hr ha2 hA2 hg
    exact near_bitmap_exclusion g (by rwa [ha,hu,h2,hd,h1])
      (by rwa [hu,h2,hd,h1]) hprime hr ha2 hA2 hg

end
end ExactFlickerTheorem.Research.LegendreM7
