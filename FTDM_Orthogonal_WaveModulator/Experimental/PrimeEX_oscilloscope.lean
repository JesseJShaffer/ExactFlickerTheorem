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

/-- FTDM-band-decoded oscilloscope trace `(R, S, C)` computed from `ExactRSCBridge.bandDecodedDepth p n n` (`v1.5.5`). -/
def bandOscilloscopeTraceAt (P : Finset ℕ) (n : ℕ) : ℕ × ℕ × ℕ :=
  (∏ p ∈ P, p ^ ExactSpecies.PrimeEX.PrimeExDefinitions.linExp
      (ExactRSCBridge.bandDecodedDepth p n n),
   ∏ p ∈ P, p ^ ExactSpecies.PrimeEX.PrimeExDefinitions.sqExp
      (ExactRSCBridge.bandDecodedDepth p n n),
   ∏ p ∈ P, p ^ ExactSpecies.PrimeEX.PrimeExDefinitions.cbExp
      (ExactRSCBridge.bandDecodedDepth p n n))

/-- FTDM-band-decoded oscilloscope sample storing `(freqR := R, amplitudeSq := S^2, phaseCb := C^3)`. -/
def readBandOscilloscopeSample (P : Finset ℕ) (n : ℕ) : PrimeEXOscilloscopeSample :=
  let (r, s, c) := bandOscilloscopeTraceAt P n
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

private theorem nat_mul_eq_one_iff {a b : ℕ} : a * b = 1 ↔ a = 1 ∧ b = 1 := by
  constructor
  · intro h
    rcases a with _ | _ | a'
    · simp at h
    · exact ⟨rfl, by linarith⟩
    · rcases b with _ | b'
      · simp at h
      · exfalso
        have hge : 2 ≤ (a' + 2) * (b' + 1) :=
          (mul_one 2).symm.le.trans (Nat.mul_le_mul (Nat.le_add_left 2 a') (Nat.succ_pos b'))
        linarith
  · rintro ⟨rfl, rfl⟩; rfl

private theorem prod_pow_eq_one_iff_sum_eq_zero {P : Finset ℕ}
    (hP : ∀ p ∈ P, 2 ≤ p) (f : ℕ → ℕ) :
    (∏ p ∈ P, p ^ f p) = 1 ↔ (∑ p ∈ P, f p) = 0 := by
  induction P using Finset.induction_on with
  | empty => simp
  | @insert p s hp_notin ih =>
    rw [Finset.prod_insert hp_notin, Finset.sum_insert hp_notin,
      nat_mul_eq_one_iff, Nat.add_eq_zero_iff,
      ih (fun q hq => hP q (Finset.mem_insert_of_mem hq))]
    refine and_congr_left fun _ => ?_
    have hp2 : 2 ≤ p := hP p (Finset.mem_insert_self p s)
    rcases eq_or_lt_of_le (Nat.zero_le (f p)) with h0 | hpos
    · rw [← h0]; simp
    · have hge2 : 2 ≤ p ^ f p :=
        (pow_one p ▸ hp2).trans (Nat.pow_le_pow_right (by linarith) (Nat.succ_le_of_lt hpos))
      exact ⟨fun h1 => absurd h1 (by linarith), fun h0 => absurd h0 (Nat.ne_of_gt hpos)⟩

theorem readBandOscilloscopeSample_eq_native_and_reconstruct {n : ℕ} (hn : 1 ≤ n) :
    let P := ExactSpecies.PrimeEX.DehydratingPrimeEx.primeSupportFinset n
    let S := readBandOscilloscopeSample P n
    S = readOscilloscopeSample P n ∧
    S.freqR * S.amplitudeSq * S.phaseCb = n ∧
    Squarefree S.freqR ∧
    (S.amplitudeSq = 1 ↔ (ExactSpecies.RSC_canonicalDefinitions.indexedRSC5Of n).B = 0) ∧
    (S.phaseCb = 1 ↔ (ExactSpecies.RSC_canonicalDefinitions.indexedRSC5Of n).ell = 0) := by
  set P := ExactSpecies.PrimeEX.DehydratingPrimeEx.primeSupportFinset n
  have hall := (ExactRSCBridge.ftdm_band_decoded_rsc_eq_canonical hn).2
  have htrace_eq : bandOscilloscopeTraceAt P n = oscilloscopeTraceAt P n := by
    unfold bandOscilloscopeTraceAt oscilloscopeTraceAt
    have hprod : ∀ g : ℕ → ℕ,
        (∏ p ∈ P, p ^ g (ExactRSCBridge.bandDecodedDepth p n n)) =
          ∏ p ∈ P, p ^ g (Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n p) :=
      fun g => Finset.prod_congr rfl fun p hp => by rw [hall p hp]
    rw [hprod, hprod, hprod]
  have hS_eq : readBandOscilloscopeSample P n = readOscilloscopeSample P n := by
    unfold readBandOscilloscopeSample readOscilloscopeSample
    rw [htrace_eq]
  have hP2 : ∀ p ∈ P, 2 ≤ p := fun p hp =>
    (((Topologies.Domains.ExactExponentDomains_PrimeEx.mem_primeDivisorSupport_iff hn).mp hp).1).two_le
  refine ⟨hS_eq, ?_, ?_, ?_, ?_⟩
  · rw [hS_eq]; exact oscilloscopeTraceAt_complete_eq_n hn
  · rw [hS_eq]
    exact (ExactSpecies.PrimeEX.RehydratingPrimeEx.rehydrateR_C_squarefree_and_coprime hn).1
  · rw [hS_eq]
    dsimp only [readOscilloscopeSample]
    set s := (oscilloscopeTraceAt P n).2.1
    have hs_sq : s ^ 2 = 1 ↔ s = 1 := by
      rw [sq, nat_mul_eq_one_iff]; exact ⟨And.left, fun h => ⟨h, h⟩⟩
    rw [hs_sq]
    exact prod_pow_eq_one_iff_sum_eq_zero hP2 _
  · rw [hS_eq]
    dsimp only [readOscilloscopeSample]
    set c := (oscilloscopeTraceAt P n).2.2
    have hc_cb : c ^ 3 = 1 ↔ c = 1 := by
      have h3 : c ^ 3 = c * (c * c) := by ring
      rw [h3, nat_mul_eq_one_iff, nat_mul_eq_one_iff]
      exact ⟨fun h => h.1, fun h => ⟨h, h, h⟩⟩
    rw [hc_cb]
    exact prod_pow_eq_one_iff_sum_eq_zero hP2 _

end

end ExactFlickerTheorem.FTDM_Orthogonal_WaveModulator.Experimental.PrimeEX_oscilloscope
