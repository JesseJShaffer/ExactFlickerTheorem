module

public import Topologies.Domains.ExactExponentDomains_PrimeEx
public import PrimePulseGenerator.PrimePulseGeneratorSource

set_option autoImplicit false

namespace ExactFlickerTheorem.ExactSpecies.PrimeEX.PrimeExDefinitions

@[expose] public section

open ExactFlickerTheorem.Topologies.Domains.NaturalNumbers (natMin)

/-- Branch-free canonical local RSC registers `(linExp, sqExp, cbExp, sqInd, sharedInd)` (`F14`): -/
def cbExp (e : ℕ) : ℕ := natMin (e % 2) (e / 2)
def linExp (e : ℕ) : ℕ := (e % 2) - cbExp e
def sqExp (e : ℕ) : ℕ := (e / 2) - cbExp e
def sqInd (e : ℕ) : ℕ := natMin 1 (sqExp e)
def sharedInd (e : ℕ) : ℕ := sqInd e * cbExp e

/-- Closed divisibility-pulse register formulas (`F16a`–`F16c`) over `ℤ` for threshold sequence `D : ℕ → ℤ` (`D k = [p^k ∣ X]`): -/
def pulseLinReg (D : ℕ → ℤ) : ℤ := D 1 - D 2
def pulseSqIndReg (D : ℕ → ℤ) : ℤ := D 2 - D 3 + D 4
def pulseCbReg (E_max : ℕ) (D : ℕ → ℤ) : ℤ :=
  ∑ b ∈ Finset.Icc 1 E_max, (D (2 * b + 1) - D (2 * b + 2))
def pulseSharedReg (E_max : ℕ) (D : ℕ → ℤ) : ℤ :=
  pulseCbReg E_max D - D 3 + D 4
def pulseSqAmpReg (E_max : ℕ) (D : ℕ → ℤ) : ℤ :=
  (∑ b ∈ Finset.Icc 1 E_max, D (2 * b)) - pulseCbReg E_max D

/-- Canonical 7-state local prime-source exponent class (`ExactExtract.md` §2, retaining `[b]` block depth). -/
inductive LocalPrimeExSpecies where
  | Neutral             -- e = 0: 1
  | PA_Single           -- e = 1: P_i
  | SQA_Square          -- e = 2: SQ-A_i
  | CA_Cube             -- e = 3: C-A_i
  | SQB_Even (b : ℕ)    -- e = 2b (b ≥ 2): SQ-B_i[b]
  | SQACA_Shared5       -- e = 5: (SQ-A/C-A)_i
  | SQBCA_Shared (b : ℕ) -- e = 2b + 3 (b ≥ 2): (SQ-B/C-A)_i[b]
  deriving DecidableEq, Repr

def classifyLocalExponent (e : ℕ) : LocalPrimeExSpecies :=
  if e == 0 then .Neutral
  else if e == 1 then .PA_Single
  else if e == 2 then .SQA_Square
  else if e == 3 then .CA_Cube
  else if e % 2 == 0 then .SQB_Even (e / 2)
  else if e == 5 then .SQACA_Shared5
  else .SQBCA_Shared ((e - 3) / 2)

/-- **Track F 9-State Global `PrimeEX` Precursor Classifier (`PrimeEXSpecies9`, `TrackF_EX_BoundedDepthCoordinates`):**
    The historical first global Exact Species partition built directly from `(smallOmega, bigOmega, repeatIndexDelta)` (`CC-7`). -/
inductive PrimeEXSpecies9 where
  | BelowTwo                -- n < 2
  | Prime                   -- (ω=1, Ω=1, ξ=0): p
  | MixedSemiprime          -- (ω=2, Ω=2, ξ=0): pq
  | PrimeSquare             -- (ω=1, Ω=2, ξ=1): p^2
  | ThreeFactorSquarefree   -- (ω=3, Ω=3, ξ=0): pqr
  | SquareLikeThreeFactor   -- (ω=2, Ω=3, ξ=1): p^2 q
  | PrimeCube               -- (ω=1, Ω=3, ξ=2): p^3
  | HigherSquarefreeComplex -- (ω≥4, Ω=ω, ξ=0)
  | HigherRepeatedComplex   -- (Ω≥4, ξ≥1)
  deriving DecidableEq, Repr

def classifyPrimeEXSpecies9 (n : ℕ) : PrimeEXSpecies9 :=
  if n < 2 then .BelowTwo
  else
    let Ω := Topologies.Domains.ExactExponentDomains_PrimeEx.bigOmega n
    let ξ := Topologies.Domains.ExactExponentDomains_PrimeEx.repeatIndexDelta n
    if Ω == 1 then .Prime
    else if Ω == 2 then (if ξ == 0 then .MixedSemiprime else .PrimeSquare)
    else if Ω == 3 then
      (if ξ == 0 then .ThreeFactorSquarefree else if ξ == 1 then .SquareLikeThreeFactor else .PrimeCube)
    else (if ξ == 0 then .HigherSquarefreeComplex else .HigherRepeatedComplex)

/-- **Anchor-Capped Visible Exponent Depth (`visibleDepth(N, p, B) = min(v_p(N), v_p(B))`, `PrimeEX` §10):** -/
def visibleDepthExec (n p B : ℕ) : ℕ :=
  natMin
    (Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n p)
    (Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec B p)

/-- **Legendre Factorial Valuation Formula (`v_p(n!) = ∑_{k=1}^{eMax(n, p)} ⌊n / p^k⌋`, `PrimeEX` §10):** -/
def legendreFactorialDepth (n p : ℕ) : ℕ :=
  if 2 ≤ p ∧ 1 ≤ n then
    ∑ k ∈ Finset.Icc 1 (Topologies.Domains.ExactExponentDomains_PrimeEx.eMaxExec n p), n / (p ^ k)
  else 0

private theorem natMin_eq_left {a b : ℕ} (h : a ≤ b) : natMin a b = a := by
  unfold natMin
  rw [Nat.sub_eq_zero_of_le h, Nat.sub_zero]

private theorem natMin_eq_right {a b : ℕ} (h : b ≤ a) : natMin a b = b := by
  unfold natMin
  exact Nat.sub_sub_self h

private theorem mod2_eq_zero_or_one (e : ℕ) : e % 2 = 0 ∨ e % 2 = 1 := by
  have hlt : e % 2 < 2 := Nat.mod_lt e (by norm_num)
  rcases eq_or_lt_of_le (Nat.zero_le (e % 2)) with h0 | hpos
  · exact Or.inl h0.symm
  · exact Or.inr (le_antisymm (Nat.lt_succ_iff.mp hlt) (Nat.succ_le_of_lt hpos))

theorem local_primeEx_reconstruct_and_exclusivity (e : ℕ) :
    linExp e + 2 * sqExp e + 3 * cbExp e = e ∧
    linExp e ≤ 1 ∧ cbExp e ≤ 1 ∧
    linExp e * cbExp e = 0 ∧ linExp e * sqExp e = 0 ∧
    linExp e + cbExp e = e % 2 := by
  have hdm : 2 * (e / 2) + e % 2 = e := Nat.div_add_mod e 2
  unfold linExp sqExp cbExp
  rcases mod2_eq_zero_or_one e with h0 | h1
  · rw [h0, natMin_eq_left (Nat.zero_le _), Nat.sub_zero, Nat.sub_zero]
    refine ⟨by linarith, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · rw [h1]
    rcases eq_or_lt_of_le (Nat.zero_le (e / 2)) with hq0 | hq_pos
    · rw [← hq0, natMin_eq_right (Nat.zero_le _)]
      have he1 : e = 1 := by linarith
      subst he1
      norm_num
    · have hq1 : 1 ≤ e / 2 := Nat.succ_le_of_lt hq_pos
      rw [natMin_eq_left hq1, Nat.sub_self]
      have hsub : 0 + 2 * (e / 2 - 1) + 3 * 1 = 2 * (e / 2) + 1 := by
        have := Nat.sub_add_cancel hq1
        linarith
      refine ⟨by linarith, by norm_num, by norm_num, by norm_num, ?_, by norm_num⟩
      simp

theorem local_primeEx_source_balance {e : ℕ} (he : 1 ≤ e) :
    linExp e + sqInd e + cbExp e = 1 + sharedInd e := by
  have hdm : 2 * (e / 2) + e % 2 = e := Nat.div_add_mod e 2
  unfold sharedInd sqInd linExp sqExp cbExp
  rcases mod2_eq_zero_or_one e with h0 | h1
  · rw [h0, natMin_eq_left (Nat.zero_le _)]
    have hq1 : 1 ≤ e / 2 := by linarith
    simp only [Nat.sub_zero, mul_zero]
    rw [natMin_eq_left hq1]
  · rw [h1]
    rcases eq_or_lt_of_le (Nat.zero_le (e / 2)) with hq0 | hq_pos
    · rw [← hq0]
      unfold natMin
      norm_num
    · have hq1 : 1 ≤ e / 2 := Nat.succ_le_of_lt hq_pos
      rcases eq_or_lt_of_le hq1 with hq_eq1 | hq_gt1
      · rw [← hq_eq1]
        unfold natMin
        norm_num
      · have hq2 : 2 ≤ e / 2 := Nat.succ_le_of_lt hq_gt1
        have hsub1 : 1 ≤ e / 2 - 1 := by
          have := Nat.sub_add_cancel hq1
          linarith
        rw [natMin_eq_left hq1, natMin_eq_left hsub1]

/-- `CC-5` (`F16a`–`F16c`): Closed pulse-chain formulas match `(linExp, sqInd, cbExp, sharedInd, sqExp)` identically. -/
theorem cc5_pulse_registers_eq_natMin_registers {e E_max : ℕ} (hE : e ≤ 2 * E_max) :
    let D : ℕ → ℤ := fun k => if k ≤ e then 1 else 0
    pulseLinReg D = (linExp e : ℤ) ∧
    pulseSqIndReg D = (sqInd e : ℤ) ∧
    pulseCbReg E_max D = (cbExp e : ℤ) ∧
    pulseSharedReg E_max D = (sharedInd e : ℤ) ∧
    pulseSqAmpReg E_max D = (sqExp e : ℤ) := by
  dsimp only
  set D : ℕ → ℤ := fun k => if k ≤ e then 1 else 0
  have hdm : 2 * (e / 2) + e % 2 = e := Nat.div_add_mod e 2
  have hrem_lt2 : e % 2 < 2 := Nat.mod_lt e (by norm_num)
  have h_lin : pulseLinReg D = (linExp e : ℤ) := by
    unfold pulseLinReg linExp cbExp
    rcases eq_or_lt_of_le (Nat.zero_le e) with rfl | he1
    · unfold natMin; simp [D]
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt he1) with rfl | he2
      · unfold natMin; simp [D]
      · have h2e : 2 ≤ e := Nat.succ_le_of_lt he2
        have h1e : 1 ≤ e := by linarith
        simp only [D, h1e, h2e, ↓reduceIte, sub_self]
        rcases mod2_eq_zero_or_one e with h0 | h1
        · rw [h0, natMin_eq_left (Nat.zero_le _)]; simp
        · rw [h1]
          have hq1 : 1 ≤ e / 2 := by linarith
          rw [natMin_eq_left hq1]; simp
  have h_sqInd : pulseSqIndReg D = (sqInd e : ℤ) := by
    unfold pulseSqIndReg sqInd sqExp cbExp
    rcases eq_or_lt_of_le (Nat.zero_le e) with rfl | he1
    · unfold natMin; simp [D]
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt he1) with rfl | he2
      · unfold natMin; simp [D]
      · rcases eq_or_lt_of_le (Nat.succ_le_of_lt he2) with rfl | he3
        · unfold natMin; simp [D]
        · rcases eq_or_lt_of_le (Nat.succ_le_of_lt he3) with rfl | he4
          · unfold natMin; simp [D]
          · have h4 : 4 ≤ e := Nat.succ_le_of_lt he4
            have h2 : 2 ≤ e := by linarith
            have h3 : 3 ≤ e := by linarith
            simp only [D, h2, h3, h4, ↓reduceIte]
            rcases mod2_eq_zero_or_one e with h0 | h1
            · rw [h0, natMin_eq_left (Nat.zero_le _)]
              have hq1 : 1 ≤ e / 2 := by linarith
              simp only [Nat.sub_zero]
              rw [natMin_eq_left hq1]
              norm_num
            · rw [h1]
              have hq2 : 2 ≤ e / 2 := by linarith
              have hq1 : 1 ≤ e / 2 := by linarith
              have hsub1 : 1 ≤ e / 2 - 1 := by
                have := Nat.sub_add_cancel hq1
                linarith
              rw [natMin_eq_left hq1, natMin_eq_left hsub1]
              norm_num
  have h_cb : pulseCbReg E_max D = (cbExp e : ℤ) := by
    unfold pulseCbReg cbExp
    rcases mod2_eq_zero_or_one e with h0 | h1
    · rw [h0, natMin_eq_left (Nat.zero_le _), Nat.cast_zero]
      apply Finset.sum_eq_zero
      intro b _
      simp only [D]
      by_cases hb1 : 2 * b + 1 ≤ e
      · have hlt_q : b < e / 2 := by
          by_contra hge
          have hle_b : e / 2 ≤ b := Nat.le_of_not_gt hge
          linarith
        have hb_succ : b + 1 ≤ e / 2 := Nat.succ_le_of_lt hlt_q
        have hb2 : 2 * b + 2 ≤ e := by linarith
        simp [hb1, hb2]
      · have hb2 : ¬ (2 * b + 2 ≤ e) := by linarith
        simp [hb1, hb2]
    · rw [h1]
      rcases eq_or_lt_of_le (Nat.zero_le (e / 2)) with hq0 | hq_pos
      · rw [← hq0, natMin_eq_right (Nat.zero_le _), Nat.cast_zero]
        have he1 : e = 1 := by linarith
        subst he1
        apply Finset.sum_eq_zero
        intro b hb
        have hb1 : 1 ≤ b := (Finset.mem_Icc.mp hb).1
        have h1' : ¬ (2 * b + 1 ≤ 1) := by linarith
        have h2' : ¬ (2 * b + 2 ≤ 1) := by linarith
        simp [D, h1', h2']
      · have hq1 : 1 ≤ e / 2 := Nat.succ_le_of_lt hq_pos
        rw [natMin_eq_left hq1, Nat.cast_one]
        have hq_le : e / 2 ≤ E_max := by linarith
        have hmem : e / 2 ∈ Finset.Icc 1 E_max := Finset.mem_Icc.mpr ⟨hq1, hq_le⟩
        rw [← Finset.add_sum_erase _ _ hmem]
        have h_at : D (2 * (e / 2) + 1) - D (2 * (e / 2) + 2) = 1 := by
          have ha : 2 * (e / 2) + 1 ≤ e := by linarith
          have hb : ¬ (2 * (e / 2) + 2 ≤ e) := by linarith
          simp [D, ha, hb]
        have h_rest :
            ∑ b ∈ (Finset.Icc 1 E_max).erase (e / 2), (D (2 * b + 1) - D (2 * b + 2)) = 0 := by
          apply Finset.sum_eq_zero
          intro b hb_er
          have hne : b ≠ e / 2 := (Finset.mem_erase.mp hb_er).1
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have hb_le : b + 1 ≤ e / 2 := Nat.succ_le_of_lt hlt
            have ha : 2 * b + 1 ≤ e := by linarith
            have hc : 2 * b + 2 ≤ e := by linarith
            simp [D, ha, hc]
          · have hb_ge : e / 2 + 1 ≤ b := Nat.succ_le_of_lt hgt
            have ha : ¬ (2 * b + 1 ≤ e) := by linarith
            have hc : ¬ (2 * b + 2 ≤ e) := by linarith
            simp [D, ha, hc]
        rw [h_at, h_rest, add_zero]
  have h_shared : pulseSharedReg E_max D = (sharedInd e : ℤ) := by
    unfold pulseSharedReg
    rw [h_cb]
    unfold sharedInd sqInd sqExp cbExp
    rcases eq_or_lt_of_le (Nat.zero_le e) with rfl | he1
    · unfold natMin; simp [D]
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt he1) with rfl | he2
      · unfold natMin; simp [D]
      · rcases eq_or_lt_of_le (Nat.succ_le_of_lt he2) with rfl | he3
        · unfold natMin; simp [D]
        · rcases eq_or_lt_of_le (Nat.succ_le_of_lt he3) with rfl | he4
          · unfold natMin; simp [D]
          · have h4 : 4 ≤ e := Nat.succ_le_of_lt he4
            have h3 : 3 ≤ e := by linarith
            simp only [D, h3, h4, ↓reduceIte]
            rcases mod2_eq_zero_or_one e with h0 | h1
            · rw [h0, natMin_eq_left (Nat.zero_le _)]; norm_num
            · rw [h1]
              have hq2 : 2 ≤ e / 2 := by linarith
              have hq1 : 1 ≤ e / 2 := by linarith
              have hsub1 : 1 ≤ e / 2 - 1 := by
                have := Nat.sub_add_cancel hq1
                linarith
              rw [natMin_eq_left hq1, natMin_eq_left hsub1]
              norm_num
  have h_sqAmp : pulseSqAmpReg E_max D = (sqExp e : ℤ) := by
    unfold pulseSqAmpReg
    rw [h_cb]
    have hrem_nonneg : 0 ≤ e % 2 := Nat.zero_le _
    have hq_le : e / 2 ≤ E_max := by linarith
    have h_even_sum : (∑ b ∈ Finset.Icc 1 E_max, D (2 * b)) = ((e / 2 : ℕ) : ℤ) := by
      have h_filt :
          (Finset.Icc 1 E_max).filter (fun b => 2 * b ≤ e) = Finset.Icc 1 (e / 2) := by
        ext b
        simp only [Finset.mem_filter, Finset.mem_Icc]
        constructor
        · rintro ⟨⟨hb1, _⟩, h2b⟩
          exact ⟨hb1, by linarith⟩
        · rintro ⟨hb1, hbq⟩
          exact ⟨⟨hb1, hbq.trans hq_le⟩, by linarith⟩
      calc
        ∑ b ∈ Finset.Icc 1 E_max, D (2 * b)
            = ∑ b ∈ (Finset.Icc 1 E_max).filter (fun b => 2 * b ≤ e), (1 : ℤ) := by
                simp [D]
        _ = ∑ _b ∈ Finset.Icc 1 (e / 2), (1 : ℤ) := by rw [h_filt]
        _ = ((Finset.Icc 1 (e / 2)).card : ℤ) := by simp
        _ = ((e / 2 : ℕ) : ℤ) := by rw [Nat.card_Icc, Nat.add_sub_cancel]
    rw [h_even_sum]
    have hcb_le : cbExp e ≤ e / 2 := by
      unfold cbExp
      rcases le_or_gt (e % 2) (e / 2) with h | h
      · rw [natMin_eq_left h]; exact h
      · rw [natMin_eq_right (le_of_lt h)]
    unfold sqExp
    rw [Nat.cast_sub hcb_le]
  exact ⟨h_lin, h_sqInd, h_cb, h_shared, h_sqAmp⟩

/-- `F17`: Same-source exponent addition amplitude conversion law. -/
theorem f17_same_source_mul_amplitude_conversion (e f : ℕ) :
    2 * ((sqExp (e + f) : ℤ) - sqExp e - sqExp f) =
      ((linExp e : ℤ) + linExp f - linExp (e + f)) +
      3 * ((cbExp e : ℤ) + cbExp f - cbExp (e + f)) := by
  have he : (linExp e : ℤ) + 2 * sqExp e + 3 * cbExp e = e := by
    exact_mod_cast (local_primeEx_reconstruct_and_exclusivity e).1
  have hf : (linExp f : ℤ) + 2 * sqExp f + 3 * cbExp f = f := by
    exact_mod_cast (local_primeEx_reconstruct_and_exclusivity f).1
  have hef : (linExp (e + f) : ℤ) + 2 * sqExp (e + f) + 3 * cbExp (e + f) = (e : ℤ) + f := by
    exact_mod_cast (local_primeEx_reconstruct_and_exclusivity (e + f)).1
  linarith

private theorem succ_div_eq_add_ite (m d : ℕ) (hd : 1 ≤ d) :
    (m + 1) / d = m / d + (if d ∣ (m + 1) then 1 else 0) := by
  have hdm : d * (m / d) + m % d = m := Nat.div_add_mod m d
  have hlt : m % d < d := Nat.mod_lt m hd
  by_cases h_eq : m % d + 1 = d
  · have hm1 : m + 1 = d * (m / d + 1) := by linarith
    have hdvd : d ∣ (m + 1) := ⟨m / d + 1, hm1⟩
    simp only [hdvd, ↓reduceIte]
    rw [hm1, Nat.mul_div_right _ hd]
  · have hlt' : m % d + 1 < d := lt_of_le_of_ne (Nat.succ_le_of_lt hlt) h_eq
    have hm1 : (m % d + 1) + (m / d) * d = m + 1 := by linarith
    have hmod : (m + 1) % d = m % d + 1 := by
      rw [← hm1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt']
    have hndvd : ¬ (d ∣ (m + 1)) := by
      intro hdvd
      have h0 := Nat.mod_eq_zero_of_dvd hdvd
      rw [hmod] at h0
      exact Nat.succ_ne_zero _ h0
    simp only [hndvd, ↓reduceIte, add_zero]
    rw [← hm1, Nat.add_mul_div_right _ _ hd, Nat.div_eq_of_lt hlt', zero_add]

private theorem pow_gt_self : ∀ (p k : ℕ), 2 ≤ p → k < p ^ k := by
  intro p k hp
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ']
    have h1 : 1 ≤ p ^ k := Nat.one_le_pow k p (by linarith)
    have h2 : 2 * p ^ k ≤ p * p ^ k := Nat.mul_le_mul_right (p ^ k) hp
    linarith

private theorem eDepthExec_one_zero {p : ℕ} (hp : Nat.Prime p) :
    Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec 1 p = 0 := by
  obtain ⟨hd, _⟩ :=
    Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec_spec (n := 1) (p := p) le_rfl hp.two_le
  by_contra hne
  exact hp.not_dvd_one (dvd_trans (dvd_pow_self p hne) hd)

private theorem eDepthExec_factorial_eq_sum_Icc_self :
    ∀ (n : ℕ) {p : ℕ}, Nat.Prime p →
      Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec (Nat.factorial n) p =
        ∑ k ∈ Finset.Icc 1 n, n / (p ^ k) := by
  intro n
  induction n with
  | zero =>
    intro p hp
    simp [Nat.factorial_zero, eDepthExec_one_zero hp]
  | succ m ih =>
    intro p hp
    have hm_fac_pos : 1 ≤ Nat.factorial m := Nat.factorial_pos m
    rw [Nat.factorial_succ,
      Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec_mul (Nat.succ_pos m) hm_fac_pos hp,
      ih hp]
    have h_last_zero : m / (p ^ (m + 1)) = 0 := by
      apply Nat.div_eq_of_lt
      exact (Nat.lt_succ_self m).trans (pow_gt_self p (m + 1) hp.two_le)
    have h_extend :
        (∑ k ∈ Finset.Icc 1 m, m / (p ^ k)) = ∑ k ∈ Finset.Icc 1 (m + 1), m / (p ^ k) := by
      have h_ins : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext k
        simp only [Finset.mem_Icc, Finset.mem_insert]
        constructor
        · rintro ⟨hk1, hkle⟩
          rcases eq_or_lt_of_le hkle with rfl | hlt
          · exact Or.inl rfl
          · exact Or.inr ⟨hk1, Nat.lt_succ_iff.mp hlt⟩
        · rintro (rfl | ⟨hk1, hkm⟩)
          · exact ⟨Nat.succ_pos m, le_rfl⟩
          · exact ⟨hk1, hkm.trans (Nat.le_succ m)⟩
      have h_not : m + 1 ∉ Finset.Icc 1 m := by
        rw [Finset.mem_Icc]
        intro h
        linarith [h.2]
      rw [h_ins, Finset.sum_insert h_not, h_last_zero, zero_add]
    rw [h_extend]
    have h_step :
        (∑ k ∈ Finset.Icc 1 (m + 1), (m + 1) / (p ^ k)) =
          (∑ k ∈ Finset.Icc 1 (m + 1), m / (p ^ k)) +
            (∑ k ∈ Finset.Icc 1 (m + 1), if p ^ k ∣ (m + 1) then 1 else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      exact succ_div_eq_add_ite m (p ^ k) (Nat.one_le_pow k p hp.pos)
    rw [h_step]
    set e := Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec (m + 1) p
    obtain ⟨hpe_dvd, hpe_not⟩ :=
      Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec_spec (Nat.succ_pos m) hp.two_le
    have he_le : e ≤ m + 1 := by
      have hpow_le : p ^ e ≤ m + 1 := Nat.le_of_dvd (Nat.succ_pos m) hpe_dvd
      exact (le_of_lt (pow_gt_self p e hp.two_le)).trans hpow_le
    have h_filt :
        (Finset.Icc 1 (m + 1)).filter (fun k => p ^ k ∣ (m + 1)) = Finset.Icc 1 e := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨hk1, _⟩, hkd⟩
        refine ⟨hk1, ?_⟩
        by_contra hgt
        have hle : e + 1 ≤ k := Nat.succ_le_of_lt (Nat.lt_of_not_ge hgt)
        exact hpe_not (dvd_trans (pow_dvd_pow p hle) hkd)
      · rintro ⟨hk1, hke⟩
        exact ⟨⟨hk1, hke.trans he_le⟩, dvd_trans (pow_dvd_pow p hke) hpe_dvd⟩
    have h_cnt :
        (∑ k ∈ Finset.Icc 1 (m + 1), if p ^ k ∣ (m + 1) then 1 else 0) = e := by
      calc
        (∑ k ∈ Finset.Icc 1 (m + 1), if p ^ k ∣ (m + 1) then 1 else 0)
            = ((Finset.Icc 1 (m + 1)).filter (fun k => p ^ k ∣ (m + 1))).card :=
                (Finset.card_filter _ _).symm
        _ = (Finset.Icc 1 e).card := by rw [h_filt]
        _ = e := by rw [Nat.card_Icc, Nat.add_sub_cancel]
    rw [h_cnt, add_comm]

private theorem eMaxAux_spec_local {x fuel m : ℕ} (hx : 2 ≤ x) (hm : 1 ≤ m) (hfuel : m ≤ fuel) :
    x ^ Topologies.Domains.ExactExponentDomains_PrimeEx.eMaxAux x fuel m ≤ m ∧
      m < x ^ (Topologies.Domains.ExactExponentDomains_PrimeEx.eMaxAux x fuel m + 1) := by
  induction fuel generalizing m with
  | zero => linarith
  | succ fuel ih =>
    unfold Topologies.Domains.ExactExponentDomains_PrimeEx.eMaxAux
    by_cases hxm : x ≤ m
    · simp only [hx, hxm, and_self, ↓reduceIte]
      have hdm : x * (m / x) + m % x = m := Nat.div_add_mod m x
      have hrem_le : m % x + 1 ≤ x := Nat.succ_le_of_lt (Nat.mod_lt m (by linarith))
      have hq1 : 1 ≤ m / x := Nat.div_pos hxm (by linarith)
      have hxm_div_le : x * (m / x) ≤ m := Nat.mul_div_le m x
      have hq_fuel : m / x ≤ fuel := by
        have h2q : 2 * (m / x) ≤ x * (m / x) := Nat.mul_le_mul_right (m / x) hx
        linarith
      obtain ⟨hlo, hhi⟩ := ih hq1 hq_fuel
      have hp1 :
          x ^ (1 + Topologies.Domains.ExactExponentDomains_PrimeEx.eMaxAux x fuel (m / x)) =
            x * x ^ Topologies.Domains.ExactExponentDomains_PrimeEx.eMaxAux x fuel (m / x) := by ring
      have hp2 :
          x ^ (1 + Topologies.Domains.ExactExponentDomains_PrimeEx.eMaxAux x fuel (m / x) + 1) =
            x * x ^ (Topologies.Domains.ExactExponentDomains_PrimeEx.eMaxAux x fuel (m / x) + 1) := by ring
      rw [hp1, hp2]
      constructor
      · exact (Nat.mul_le_mul_left x hlo).trans hxm_div_le
      · have hq_le :
            m / x + 1 ≤
              x ^ (Topologies.Domains.ExactExponentDomains_PrimeEx.eMaxAux x fuel (m / x) + 1) :=
          Nat.succ_le_of_lt hhi
        have hmul_le := Nat.mul_le_mul_left x hq_le
        exact Nat.lt_of_succ_le (by linarith)
    · simp only [hxm, and_false, ↓reduceIte, pow_zero, zero_add, pow_one]
      exact ⟨hm, Nat.lt_of_not_ge hxm⟩

/-- **PrimeEX Multi-Use Laws (`visibleDepth`, Legendre `v_p(n!)`, Complete QR `N^2`/`N^3`, & TDM Cycle Carry):**
    For `1 ≤ n, B`, prime `p`, modulus `2 ≤ x` (`q = n / x`, `r = n % x`), and TDM period `1 ≤ m`:
    1. For `a ≤ eDepthExec B p`, `(n % B) % (p ^ a) = n % (p ^ a)`, and when `eDepthExec n p < eDepthExec B p`,
       `visibleDepthExec n p B = eDepthExec n p` and `eDepthExec (n % B) p = eDepthExec n p`,
    2. **Legendre's Formula:** `eDepthExec (Nat.factorial n) p = legendreFactorialDepth n p`,
    3. **Complete QR Square & Cube (`PEX6`):**
       `n ^ 2 / x = x * q ^ 2 + 2 * q * r + (r ^ 2) / x ∧ (n ^ 2) % x = (r ^ 2) % x` and
       `n ^ 3 / x = x ^ 2 * q ^ 3 + 3 * x * q ^ 2 * r + 3 * q * r ^ 2 + (r ^ 3) / x ∧ (n ^ 3) % x = (r ^ 3) % x`,
    4. **TDM Cycle Carry (`T_m(z)^m = z I`):** `∑ j ∈ Finset.range m, (((n % m + j) % m + 1) / m) = 1`. -/
theorem primeEX_visibleDepth_legendre_and_qrPower_laws
    {n p B a x m : ℕ} (hn : 1 ≤ n) (hB : 1 ≤ B) (hp : Nat.Prime p)
    (ha : a ≤ Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec B p)
    (hx : 2 ≤ x) (hm : 1 ≤ m) :
    let q := n / x
    let r := n % x
    (n % B) % (p ^ a) = n % (p ^ a) ∧
    (Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n p <
        Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec B p →
      visibleDepthExec n p B = Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n p ∧
      Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec (n % B) p =
        Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n p) ∧
    Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec (Nat.factorial n) p =
      legendreFactorialDepth n p ∧
    n ^ 2 / x = x * q ^ 2 + 2 * q * r + (r ^ 2) / x ∧
    (n ^ 2) % x = (r ^ 2) % x ∧
    n ^ 3 / x = x ^ 2 * q ^ 3 + 3 * x * q ^ 2 * r + 3 * q * (r ^ 2) + (r ^ 3) / x ∧
    (n ^ 3) % x = (r ^ 3) % x ∧
    (∑ j ∈ Finset.range m, (((n % m + j) % m + 1) / m)) = 1 := by
  dsimp only
  obtain ⟨hB_dvd, _⟩ := Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec_spec hB hp.two_le
  have hpa_dvd_B : p ^ a ∣ B := dvd_trans (pow_dvd_pow p ha) hB_dvd
  have h_mod_pa : (n % B) % (p ^ a) = n % (p ^ a) := Nat.mod_mod_of_dvd n hpa_dvd_B
  have h_vis :
      Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n p <
        Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec B p →
      visibleDepthExec n p B = Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n p ∧
      Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec (n % B) p =
        Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n p := by
    intro hlt
    have hv : visibleDepthExec n p B = Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n p := by
      unfold visibleDepthExec
      exact natMin_eq_left (le_of_lt hlt)
    set en := Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n p
    obtain ⟨hen_dvd, hen_not⟩ :=
      Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec_spec hn hp.two_le
    change p ^ en ∣ n at hen_dvd
    change ¬ (p ^ (en + 1) ∣ n) at hen_not
    have hen1_le_B : en + 1 ≤ Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec B p :=
      Nat.succ_le_of_lt hlt
    have hpe1_dvd_B : p ^ (en + 1) ∣ B := dvd_trans (pow_dvd_pow p hen1_le_B) hB_dvd
    have hpe_dvd_B : p ^ en ∣ B := dvd_trans (pow_dvd_pow p (Nat.le_succ en)) hpe1_dvd_B
    have hdmB : B * (n / B) + n % B = n := Nat.div_add_mod n B
    have hnB_pos : 1 ≤ n % B := by
      by_contra h0
      have hmod0 : n % B = 0 := Nat.eq_zero_of_not_pos h0
      have hB_dvd_n : B ∣ n := Nat.dvd_of_mod_eq_zero hmod0
      exact hen_not (dvd_trans hpe1_dvd_B hB_dvd_n)
    have hpe_dvd_rem : p ^ en ∣ n % B := by
      have hmod_en : (n % B) % (p ^ en) = n % (p ^ en) := Nat.mod_mod_of_dvd n hpe_dvd_B
      rw [Nat.mod_eq_zero_of_dvd hen_dvd] at hmod_en
      exact Nat.dvd_of_mod_eq_zero hmod_en
    have hpe1_not_rem : ¬ (p ^ (en + 1) ∣ n % B) := by
      intro hbad
      apply hen_not
      conv_rhs => rw [← hdmB]
      exact dvd_add (dvd_mul_of_dvd_left hpe1_dvd_B (n / B)) hbad
    obtain ⟨hrem_dvd, hrem_not⟩ :=
      Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec_spec hnB_pos hp.two_le
    have h_eq_en : Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec (n % B) p = en := by
      apply le_antisymm
      · by_contra hgt
        have hle := Nat.succ_le_of_lt (Nat.lt_of_not_ge hgt)
        exact hpe1_not_rem (dvd_trans (pow_dvd_pow p hle) hrem_dvd)
      · by_contra hgt
        have hle := Nat.succ_le_of_lt (Nat.lt_of_not_ge hgt)
        exact hrem_not (dvd_trans (pow_dvd_pow p hle) hpe_dvd_rem)
    exact ⟨hv, h_eq_en⟩
  have h_leg :
      Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec (Nat.factorial n) p =
        legendreFactorialDepth n p := by
    rw [eDepthExec_factorial_eq_sum_Icc_self n hp]
    unfold legendreFactorialDepth
    simp only [hp.two_le, hn, and_self, ↓reduceIte]
    set em := Topologies.Domains.ExactExponentDomains_PrimeEx.eMaxExec n p
    obtain ⟨hem_lo, hem_hi⟩ := eMaxAux_spec_local hp.two_le hn le_rfl
    change p ^ em ≤ n at hem_lo
    change n < p ^ (em + 1) at hem_hi
    have hem_le_n : em ≤ n := (le_of_lt (pow_gt_self p em hp.two_le)).trans hem_lo
    have h_sub : Finset.Icc 1 em ⊆ Finset.Icc 1 n :=
      fun k hk => Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1, (Finset.mem_Icc.mp hk).2.trans hem_le_n⟩
    symm
    refine Finset.sum_subset h_sub ?_
    intro k hk_n hk_not
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk_n).1
    have hk_gt : em + 1 ≤ k := by
      by_contra hle
      exact hk_not (Finset.mem_Icc.mpr ⟨hk1, Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hle)⟩)
    apply Nat.div_eq_of_lt
    exact lt_of_lt_of_le hem_hi (Nat.pow_le_pow_right hp.pos hk_gt)
  set q := n / x
  set r := n % x
  have hqr : x * q + r = n := Nat.div_add_mod n x
  have hx_pos : 0 < x := by linarith
  have h_sq_eq : n ^ 2 = r ^ 2 + (x * q ^ 2 + 2 * q * r) * x := by
    rw [← hqr]
    ring
  have h_sq_div : n ^ 2 / x = x * q ^ 2 + 2 * q * r + (r ^ 2) / x := by
    rw [h_sq_eq, Nat.add_mul_div_right _ _ hx_pos, add_comm]
  have h_sq_mod : (n ^ 2) % x = (r ^ 2) % x := by
    rw [h_sq_eq, Nat.add_mul_mod_self_right]
  have h_cb_eq : n ^ 3 = r ^ 3 + (x ^ 2 * q ^ 3 + 3 * x * q ^ 2 * r + 3 * q * (r ^ 2)) * x := by
    rw [← hqr]
    ring
  have h_cb_div : n ^ 3 / x = x ^ 2 * q ^ 3 + 3 * x * q ^ 2 * r + 3 * q * (r ^ 2) + (r ^ 3) / x := by
    rw [h_cb_eq, Nat.add_mul_div_right _ _ hx_pos, add_comm]
  have h_cb_mod : (n ^ 3) % x = (r ^ 3) % x := by
    rw [h_cb_eq, Nat.add_mul_mod_self_right]
  have h_tdm : (∑ j ∈ Finset.range m, (((n % m + j) % m + 1) / m)) = 1 := by
    have hrm_lt : n % m < m := Nat.mod_lt n hm
    have hrm_le : n % m ≤ m - 1 := Nat.le_sub_one_of_lt hrm_lt
    set j₀ := m - 1 - n % m
    have hj₀_lt : j₀ < m := by
      have hm1 : m - 1 < m := Nat.sub_lt hm Nat.zero_lt_one
      exact lt_of_le_of_lt (Nat.sub_le _ _) hm1
    have hj₀_mem : j₀ ∈ Finset.range m := Finset.mem_range.mpr hj₀_lt
    rw [← Finset.add_sum_erase _ _ hj₀_mem]
    have hsum_j₀ : n % m + j₀ = m - 1 := by
      dsimp only [j₀]
      exact Nat.add_sub_of_le hrm_le
    have hm_sub : m - 1 + 1 = m := Nat.sub_add_cancel hm
    have h_at : ((n % m + j₀) % m + 1) / m = 1 := by
      rw [hsum_j₀, Nat.mod_eq_of_lt (by linarith : m - 1 < m), hm_sub, Nat.div_self hm]
    have h_rest :
        (∑ j ∈ (Finset.range m).erase j₀, (((n % m + j) % m + 1) / m)) = 0 := by
      apply Finset.sum_eq_zero
      intro j hj_er
      have hj_ne : j ≠ j₀ := (Finset.mem_erase.mp hj_er).1
      have hj_lt : j < m := Finset.mem_range.mp (Finset.mem_erase.mp hj_er).2
      apply Nat.div_eq_of_lt
      rcases lt_or_gt_of_ne hj_ne with hlt | hgt
      · have hlt_m1 : n % m + j < m - 1 := by
          calc
            n % m + j < n % m + j₀ := Nat.add_lt_add_left hlt (n % m)
            _ = m - 1 := hsum_j₀
        rw [Nat.mod_eq_of_lt (by linarith : n % m + j < m)]
        linarith
      · have hge_m : m ≤ n % m + j := by
          have hj_ge : j₀ + 1 ≤ j := Nat.succ_le_of_lt hgt
          calc
            m = (m - 1) + 1 := hm_sub.symm
            _ = (n % m + j₀) + 1 := by rw [hsum_j₀]
            _ ≤ n % m + j := by linarith
        have h_decomp : (n % m + j - m) + 1 * m = n % m + j := by
          rw [one_mul]
          exact Nat.sub_add_cancel hge_m
        have hlt_sub : n % m + j - m < m - 1 := by
          have hlt2 : n % m + j < m + (m - 1) := by linarith
          have := Nat.sub_add_cancel hge_m
          linarith
        have hmod_eq : (n % m + j) % m = n % m + j - m := by
          conv_lhs => rw [← h_decomp]
          rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by linarith : n % m + j - m < m)]
        rw [hmod_eq]
        linarith
    rw [h_at, h_rest, add_zero]
  exact ⟨h_mod_pa, h_vis, h_leg, h_sq_div, h_sq_mod, h_cb_div, h_cb_mod, h_tdm⟩

end

end ExactFlickerTheorem.ExactSpecies.PrimeEX.PrimeExDefinitions
