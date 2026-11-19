module

public import FTDM_Orthogonal_WaveModulator.Experimental.PrimePulseWaveSampler
public import ExactSpecies.PrimeEX.RehydratingPrimeEx

set_option autoImplicit false

namespace ExactFlickerTheorem.FTDM_Orthogonal_WaveModulator.Experimental.PrimeEX_oscilloscope

@[expose] public section

/-- Named oscilloscope sample reading `R` as Frequency, `S^2` as Amplitude, and `C^3` as Phase (`ORT-2`). -/
structure PrimeEXOscilloscopeSample where
  n : ℕ
  freqR : ℕ
  amplitudeSq : ℕ
  phaseCb : ℕ
  deriving DecidableEq, Repr

/-- Per-coordinate PrimeEX oscilloscope trace `(R_trace, S_trace, C_trace)` over active channel support `P`. -/
def oscilloscopeTraceAt (P : Finset ℕ) (n : ℕ) : ℕ × ℕ × ℕ :=
  (∏ p ∈ P, p ^ ExactSpecies.PrimeEX.PrimeExDefinitions.linExp
      (Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n p),
   ∏ p ∈ P, p ^ ExactSpecies.PrimeEX.PrimeExDefinitions.sqExp
      (Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n p),
   ∏ p ∈ P, p ^ ExactSpecies.PrimeEX.PrimeExDefinitions.cbExp
      (Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n p))

def readOscilloscopeSample (P : Finset ℕ) (n : ℕ) : PrimeEXOscilloscopeSample :=
  let (r, s, c) := oscilloscopeTraceAt P n
  { n := n, freqR := r, amplitudeSq := s ^ 2, phaseCb := c ^ 3 }

private theorem trace_prod_eq_primePower_prod (P : Finset ℕ) (n : ℕ) :
    (oscilloscopeTraceAt P n).1 * (oscilloscopeTraceAt P n).2.1 ^ 2 * (oscilloscopeTraceAt P n).2.2 ^ 3 =
      ∏ p ∈ P, p ^ Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n p := by
  dsimp only [oscilloscopeTraceAt]
  rw [← Finset.prod_pow, ← Finset.prod_pow, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p _ =>
    ExactSpecies.PrimeEX.ExSquareExCubeAbsorbers.local_factors_prod_eq_pow p
      (Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n p)

theorem oscilloscopeTraceAt_complete_eq_n {n : ℕ} (hn : 1 ≤ n) :
    let (R_t, S_t, C_t) := oscilloscopeTraceAt (ExactSpecies.PrimeEX.DehydratingPrimeEx.primeSupportFinset n) n
    R_t * S_t ^ 2 * C_t ^ 3 = n :=
  ExactSpecies.PrimeEX.RehydratingPrimeEx.rehydrateValue_dehydrateNat_eq hn

theorem oscilloscopeTraceAt_dvd_n {P : Finset ℕ} {n : ℕ}
    (hn : 1 ≤ n) (hP : ∀ p ∈ P, Nat.Prime p) :
    let (R_t, S_t, C_t) := oscilloscopeTraceAt P n
    (R_t * S_t ^ 2 * C_t ^ 3) ∣ n := by
  dsimp only
  rw [trace_prod_eq_primePower_prod P n]
  induction P using Finset.induction_on with
  | empty => simp
  | @insert p s hp_notin ih =>
    rw [Finset.prod_insert hp_notin]
    have hp_pr : Nat.Prime p := hP p (Finset.mem_insert_self p s)
    have hp_dvd : p ^ Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n p ∣ n :=
      (Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec_spec hn hp_pr.two_le).1
    have hs_dvd : (∏ q ∈ s, q ^ Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n q) ∣ n :=
      ih fun q hq => hP q (Finset.mem_insert_of_mem hq)
    have hcop : Nat.Coprime
        (p ^ Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n p)
        (∏ q ∈ s, q ^ Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n q) := by
      refine Nat.Coprime.prod_right fun q hq => ?_
      have hq_pr : Nat.Prime q := hP q (Finset.mem_insert_of_mem hq)
      have hne : p ≠ q := fun he => hp_notin (he ▸ hq)
      have hnd : ¬ (p ∣ q) := fun hd => hne ((hq_pr.eq_one_or_self_of_dvd p hd).resolve_left hp_pr.ne_one)
      exact ((hp_pr.coprime_iff_not_dvd.mpr hnd).pow_left _).pow_right _
    exact hcop.mul_dvd_of_dvd_of_dvd hp_dvd hs_dvd

end

end ExactFlickerTheorem.FTDM_Orthogonal_WaveModulator.Experimental.PrimeEX_oscilloscope
