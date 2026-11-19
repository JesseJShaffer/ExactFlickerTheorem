module

public import FlickerWaveform.Evolution.FibonacciGearTransitions
public import ExactSpecies.PseudoExactSpeciesDefinitions

set_option autoImplicit false

namespace ExactFlickerTheorem.FlickerWaveform.Evolution.PseudoFibonacciGearTransitions

@[expose] public section

/-- One-step prime-factor promotion on `IndexedRSC5Tuple` when multiplying by a prime `q`:
    tracks exact `(e = 0 → 1 → 2 → 3 → 4 → 2b+1 → 2b+2)` transitions (`IdeasConvoContinued.pdf` pp. 32–33). -/
def promoteExponent5Tuple (oldExp : ℕ) (I : ExactSpecies.RSC_canonicalDefinitions.IndexedRSC5Tuple) :
    ExactSpecies.RSC_canonicalDefinitions.IndexedRSC5Tuple :=
  let k' := I.k - ExactSpecies.PrimeEX.PrimeExDefinitions.linExp oldExp +
              ExactSpecies.PrimeEX.PrimeExDefinitions.linExp (oldExp + 1)
  let j' := I.j - ExactSpecies.PrimeEX.PrimeExDefinitions.sqInd oldExp +
              ExactSpecies.PrimeEX.PrimeExDefinitions.sqInd (oldExp + 1)
  let ell' := I.ell - ExactSpecies.PrimeEX.PrimeExDefinitions.cbExp oldExp +
                ExactSpecies.PrimeEX.PrimeExDefinitions.cbExp (oldExp + 1)
  let s' := I.s - ExactSpecies.PrimeEX.PrimeExDefinitions.sharedInd oldExp +
              ExactSpecies.PrimeEX.PrimeExDefinitions.sharedInd (oldExp + 1)
  let B' := I.B - ExactSpecies.PrimeEX.PrimeExDefinitions.sqExp oldExp +
              ExactSpecies.PrimeEX.PrimeExDefinitions.sqExp (oldExp + 1)
  { k := k', j := j', j0 := j' - s', ell := ell', c0 := ell' - s', s := s', B := B' }

/-- Power-gear coordinate `Y_n(B_0, d) = B_0 * F_n^d` and physical step `Δ_n^{(d)} = B_0 * (F_{n+1}^d - F_n^d)` (`Gear` §9). -/
def powerGearCoord (B_0 d n : ℕ) : ℕ := B_0 * (FibonacciGearTransitions.fibExec n) ^ d
def powerGearStep (B_0 d n : ℕ) : ℕ := powerGearCoord B_0 d (n + 1) - powerGearCoord B_0 d n

private theorem eDepthExec_prime_self_and_other {q p : ℕ} (hq : Nat.Prime q) (hp : Nat.Prime p) :
    Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec q q = 1 ∧
    (p ≠ q → Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec q p = 0) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨hd, hnot⟩ :=
      Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec_spec hq.pos hq.two_le
    apply le_antisymm
    · by_contra hgt
      have h2 : 2 ≤ Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec q q :=
        Nat.succ_le_of_lt (Nat.lt_of_not_ge hgt)
      have hsq : q * q ∣ q := by simpa [sq] using dvd_trans (pow_dvd_pow q h2) hd
      have hle := Nat.le_of_dvd hq.pos hsq
      have h2q := Nat.mul_le_mul_right q hq.two_le
      have hq1 := hq.pos
      linarith [hle, h2q, hq1]
    · by_contra h0
      rw [Nat.eq_zero_of_not_pos h0, zero_add, pow_one] at hnot
      exact hnot (dvd_refl q)
  · intro hne
    obtain ⟨hd, _⟩ :=
      Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec_spec hq.pos hp.two_le
    by_contra hpos
    exact hne ((Nat.prime_dvd_prime_iff_eq hp hq).mp (dvd_trans (dvd_pow_self p hpos) hd))

private theorem primeSupport_mul_prime {n q : ℕ} (hn : 1 ≤ n) (hq : Nat.Prime q) :
    ExactSpecies.PrimeEX.DehydratingPrimeEx.primeSupportFinset (n * q) =
      insert q (ExactSpecies.PrimeEX.DehydratingPrimeEx.primeSupportFinset n) := by
  have hnq_pos : 1 ≤ n * q := Nat.mul_pos hn hq.pos
  ext p
  unfold ExactSpecies.PrimeEX.DehydratingPrimeEx.primeSupportFinset
  rw [Topologies.Domains.ExactExponentDomains_PrimeEx.mem_primeDivisorSupport_iff hnq_pos,
    Finset.mem_insert,
    Topologies.Domains.ExactExponentDomains_PrimeEx.mem_primeDivisorSupport_iff hn]
  constructor
  · rintro ⟨hp, hdvd⟩
    rcases hp.dvd_mul.mp hdvd with hpn | hpq
    · exact Or.inr ⟨hp, hpn⟩
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp hq).mp hpq)
  · rintro (rfl | ⟨hp, hpn⟩)
    · exact ⟨hq, dvd_mul_left p n⟩
    · exact ⟨hp, dvd_mul_of_dvd_left hpn q⟩

private theorem sum_primeSupport_mul_prime {n q : ℕ} (hn : 1 ≤ n) (hq : Nat.Prime q)
    (f : ℕ → ℕ) (hf0 : f 0 = 0) :
    let S := ExactSpecies.PrimeEX.DehydratingPrimeEx.primeSupportFinset n
    let e := Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n q
    f e ≤ ∑ p ∈ S, f (Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n p) ∧
    (∑ p ∈ ExactSpecies.PrimeEX.DehydratingPrimeEx.primeSupportFinset (n * q),
        f (Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec (n * q) p)) =
      (∑ p ∈ S, f (Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n p)) - f e + f (e + 1) := by
  dsimp only
  set S := ExactSpecies.PrimeEX.DehydratingPrimeEx.primeSupportFinset n
  set e := Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n q
  have he_nq_self : Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec (n * q) q = e + 1 := by
    rw [Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec_mul hn hq.pos hq,
      (eDepthExec_prime_self_and_other hq hq).1]
  have he_nq_other : ∀ p ∈ S, p ≠ q →
      Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec (n * q) p =
        Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n p := by
    intro p hp hne
    obtain ⟨hp_pr, _⟩ :=
      (Topologies.Domains.ExactExponentDomains_PrimeEx.mem_primeDivisorSupport_iff hn).mp hp
    rw [Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec_mul hn hq.pos hp_pr,
      (eDepthExec_prime_self_and_other hq hp_pr).2 hne, add_zero]
  rw [primeSupport_mul_prime hn hq]
  by_cases hq_in : q ∈ S
  · have hle : f e ≤ ∑ p ∈ S, f (Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n p) :=
      Finset.single_le_sum (f := fun p => f (Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n p))
        (fun _ _ => Nat.zero_le _) hq_in
    refine ⟨hle, ?_⟩
    rw [Finset.insert_eq_of_mem hq_in]
    have hins : insert q (S.erase q) = S := Finset.insert_erase hq_in
    have hnot_er : q ∉ S.erase q := by simp
    conv_lhs => rw [← hins, Finset.sum_insert hnot_er]
    conv_rhs => rw [← hins, Finset.sum_insert hnot_er]
    have hcongr :
        (∑ p ∈ S.erase q, f (Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec (n * q) p)) =
          ∑ p ∈ S.erase q, f (Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n p) := by
      refine Finset.sum_congr rfl fun p hp => ?_
      obtain ⟨hne, hpS⟩ := Finset.mem_erase.mp hp
      rw [he_nq_other p hpS hne]
    rw [he_nq_self, hcongr]
    set R := ∑ p ∈ S.erase q, f (Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n p)
    change f (e + 1) + R = (f e + R) - f e + f (e + 1)
    rw [Nat.add_comm (f e) R, Nat.add_sub_cancel, Nat.add_comm]
  · have he0 : e = 0 := by
      obtain ⟨hd, _⟩ := Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec_spec hn hq.two_le
      by_contra hpos
      apply hq_in
      exact (Topologies.Domains.ExactExponentDomains_PrimeEx.mem_primeDivisorSupport_iff hn).mpr
        ⟨hq, dvd_trans (dvd_pow_self q hpos) hd⟩
    rw [he0, hf0]
    refine ⟨Nat.zero_le _, ?_⟩
    rw [Finset.sum_insert hq_in, he_nq_self, he0, Nat.sub_zero]
    have hcongr :
        (∑ p ∈ S, f (Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec (n * q) p)) =
          ∑ p ∈ S, f (Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n p) := by
      refine Finset.sum_congr rfl fun p hp => ?_
      have hne : p ≠ q := fun h => hq_in (h ▸ hp)
      rw [he_nq_other p hp hne]
    rw [hcongr, Nat.add_comm]

theorem promoteExponent5Tuple_matches_indexedRSC5Of
    {n q : ℕ} (hn : 1 ≤ n) (hq : Nat.Prime q) :
    promoteExponent5Tuple
      (Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n q)
      (ExactSpecies.RSC_canonicalDefinitions.indexedRSC5Of n) =
    ExactSpecies.RSC_canonicalDefinitions.indexedRSC5Of (n * q) := by
  unfold promoteExponent5Tuple ExactSpecies.RSC_canonicalDefinitions.indexedRSC5Of
  dsimp only
  have hk := (sum_primeSupport_mul_prime hn hq ExactSpecies.PrimeEX.PrimeExDefinitions.linExp rfl).2.symm
  have hj := (sum_primeSupport_mul_prime hn hq ExactSpecies.PrimeEX.PrimeExDefinitions.sqInd rfl).2.symm
  have hell := (sum_primeSupport_mul_prime hn hq ExactSpecies.PrimeEX.PrimeExDefinitions.cbExp rfl).2.symm
  have hs := (sum_primeSupport_mul_prime hn hq ExactSpecies.PrimeEX.PrimeExDefinitions.sharedInd rfl).2.symm
  have hB := (sum_primeSupport_mul_prime hn hq ExactSpecies.PrimeEX.PrimeExDefinitions.sqExp rfl).2.symm
  rw [hk, hj, hell, hs, hB]

theorem pseudoRankModelA_step_bound {n q : ℕ} (hn : 1 ≤ n) (hq : Nat.Prime q) :
    let r0 := ExactSpecies.PseudoRSC_canonicalDefinitions.pseudoRankModelA
                (ExactSpecies.RSC_canonicalDefinitions.indexedRSC5Of n)
    let r1 := ExactSpecies.PseudoRSC_canonicalDefinitions.pseudoRankModelA
                (ExactSpecies.RSC_canonicalDefinitions.indexedRSC5Of (n * q))
    r0 ≤ r1 ∧ r1 ≤ r0 + 1 := by
  dsimp only
  have hnq : 1 ≤ n * q := Nat.mul_pos hn hq.pos
  rw [ExactSpecies.PseudoRSC_canonicalDefinitions.pseudoRankModelA_eq_sum_ceil_half hn,
    ExactSpecies.PseudoRSC_canonicalDefinitions.pseudoRankModelA_eq_sum_ceil_half hnq]
  obtain ⟨hle_sum, h_eq⟩ := sum_primeSupport_mul_prime hn hq (fun e => (e + 1) / 2) rfl
  rw [h_eq]
  set e := Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n q
  set S0 := ∑ p ∈ ExactSpecies.PrimeEX.DehydratingPrimeEx.primeSupportFinset n,
      (Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec n p + 1) / 2
  have hdiv_mono : (e + 1) / 2 ≤ (e + 1 + 1) / 2 := Nat.div_le_div_right (Nat.le_succ _)
  have hdiv_step : (e + 1 + 1) / 2 ≤ (e + 1) / 2 + 1 := by
    calc
      (e + 1 + 1) / 2 ≤ ((e + 1) + 1 * 2) / 2 := Nat.div_le_div_right (by linarith)
      _ = (e + 1) / 2 + 1 := Nat.add_mul_div_right (e + 1) 1 (by norm_num)
  have hsub_add : S0 - (e + 1) / 2 + (e + 1) / 2 = S0 := Nat.sub_add_cancel hle_sum
  exact ⟨by linarith [hdiv_mono, hsub_add], by linarith [hdiv_step, hsub_add]⟩

private theorem pow_sub_pow_eq_sub_mul_geom {x y : ℕ} (hle : y ≤ x) (d : ℕ) :
    x ^ d - y ^ d = (x - y) * ∑ h ∈ Finset.range d, x ^ (d - 1 - h) * y ^ h := by
  induction d with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ']
    simp only [Nat.add_sub_cancel, Nat.sub_zero, pow_zero, mul_one]
    have hsum_rew :
        (∑ i ∈ Finset.range k, x ^ (k - (i + 1)) * y ^ (i + 1)) =
          y * ∑ i ∈ Finset.range k, x ^ (k - 1 - i) * y ^ i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hexp : k - (i + 1) = k - 1 - i := by
        rw [Nat.add_comm i 1, ← Nat.sub_sub]
      rw [hexp, pow_succ']
      ring
    rw [hsum_rew]
    set S := ∑ i ∈ Finset.range k, x ^ (k - 1 - i) * y ^ i
    have hpow_le : y ^ k ≤ x ^ k := Nat.pow_le_pow_left hle k
    apply Nat.sub_eq_of_eq_add
    symm
    calc
      (x - y) * (y * S + x ^ k) + y ^ (k + 1)
          = y * ((x - y) * S + y ^ k) + (x - y) * x ^ k := by rw [pow_succ']; ring
      _ = y * x ^ k + (x - y) * x ^ k := by rw [← ih, Nat.sub_add_cancel hpow_le]
      _ = (x - y + y) * x ^ k := by ring
      _ = x ^ (k + 1) := by rw [Nat.sub_add_cancel hle, pow_succ']

/-- **`Gear` §9 Power-Gear Step Factorization (`Δ_n^{(2)} = B_0 * F_{n-1} * F_{n+2}` for squares):** -/
theorem powerGearStep_factorization_and_square_step (B_0 d n : ℕ) (hn : 2 ≤ n) :
    let F := FibonacciGearTransitions.fibExec
    powerGearStep B_0 d n =
      B_0 * F (n - 1) * (∑ h ∈ Finset.range d, F (n + 1) ^ (d - 1 - h) * F n ^ h) ∧
    powerGearStep B_0 2 n = B_0 * F (n - 1) * F (n + 2) := by
  dsimp only
  set F := FibonacciGearTransitions.fibExec
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 2 := ⟨n - 2, (Nat.sub_add_cancel hn).symm⟩
  have hf_rec : F (m + 3) = F (m + 1) + F (m + 2) := rfl
  have hle : F (m + 2) ≤ F (m + 3) := by rw [hf_rec]; exact Nat.le_add_left _ _
  have hsub : F (m + 3) - F (m + 2) = F (m + 1) := by rw [hf_rec]; exact Nat.add_sub_cancel _ _
  have hpred : m + 2 - 1 = m + 1 := rfl
  have hfact : ∀ k : ℕ, powerGearStep B_0 k (m + 2) =
      B_0 * F (m + 1) * (∑ h ∈ Finset.range k, F (m + 3) ^ (k - 1 - h) * F (m + 2) ^ h) := by
    intro k
    unfold powerGearStep powerGearCoord
    change B_0 * F (m + 3) ^ k - B_0 * F (m + 2) ^ k = _
    rw [← Nat.mul_sub_left_distrib, pow_sub_pow_eq_sub_mul_geom hle k, hsub, mul_assoc]
  rw [hpred]
  refine ⟨hfact d, ?_⟩
  rw [hfact 2]
  congr 1
  rw [Finset.sum_range_succ, Finset.sum_range_one]
  show F (m + 3) ^ 1 * F (m + 2) ^ 0 + F (m + 3) ^ 0 * F (m + 2) ^ 1 = F (m + 2) + F (m + 3)
  ring

private theorem eDepthExec_pow_prime {M p : ℕ} (hM : 1 ≤ M) (hp : Nat.Prime p) (k : ℕ) :
    Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec (M ^ k) p =
      k * Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec M p := by
  induction k with
  | zero =>
    simp only [pow_zero, zero_mul]
    obtain ⟨hd, _⟩ :=
      Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec_spec (n := 1) le_rfl hp.two_le
    by_contra hpos
    exact hp.not_dvd_one (dvd_trans (dvd_pow_self p hpos) hd)
  | succ k ih =>
    rw [pow_succ',
      Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec_mul hM (Nat.one_le_pow k M hM) hp,
      ih]
    ring

private theorem primeSupport_pow {M k : ℕ} (hM : 1 ≤ M) (hk : 1 ≤ k) :
    ExactSpecies.PrimeEX.DehydratingPrimeEx.primeSupportFinset (M ^ k) =
      ExactSpecies.PrimeEX.DehydratingPrimeEx.primeSupportFinset M := by
  have hMk : 1 ≤ M ^ k := Nat.one_le_pow k M hM
  have hk0 : k ≠ 0 := by linarith [hk]
  ext p
  unfold ExactSpecies.PrimeEX.DehydratingPrimeEx.primeSupportFinset
  rw [Topologies.Domains.ExactExponentDomains_PrimeEx.mem_primeDivisorSupport_iff hMk,
    Topologies.Domains.ExactExponentDomains_PrimeEx.mem_primeDivisorSupport_iff hM]
  exact ⟨fun ⟨hp, hdvd⟩ => ⟨hp, hp.dvd_of_dvd_pow hdvd⟩,
    fun ⟨hp, hdvd⟩ => ⟨hp, dvd_pow hdvd hk0⟩⟩

private theorem even_local_registers (u : ℕ) :
    ExactSpecies.PrimeEX.PrimeExDefinitions.cbExp (2 * u) = 0 ∧
    ExactSpecies.PrimeEX.PrimeExDefinitions.linExp (2 * u) = 0 ∧
    ExactSpecies.PrimeEX.PrimeExDefinitions.sqExp (2 * u) = u := by
  have hm : (2 * u) % 2 = 0 := Nat.mul_mod_right 2 u
  have hd : (2 * u) / 2 = u := Nat.mul_div_right u (by norm_num)
  have hcb : ExactSpecies.PrimeEX.PrimeExDefinitions.cbExp (2 * u) = 0 := by
    unfold ExactSpecies.PrimeEX.PrimeExDefinitions.cbExp Topologies.Domains.NaturalNumbers.natMin
    rw [hm, Nat.zero_sub]
  refine ⟨hcb, ?_, ?_⟩
  · unfold ExactSpecies.PrimeEX.PrimeExDefinitions.linExp
    rw [hm, hcb]
  · unfold ExactSpecies.PrimeEX.PrimeExDefinitions.sqExp
    rw [hd, hcb, Nat.sub_zero]

/-- **`Gear` §5 Even-Power Pseudo-Rank Compression:** For `n ≥ 3` (`F_n ≥ 2`) and `b ≥ 1`,
    `F_n^{2b}` has Model B rank `ρ_B = 1` (`Chain-2 PseudoSquare`) and Model A rank `ρ_A = b * Ω(F_n)`. -/
theorem even_power_fib_pseudoRanks {n b : ℕ} (hn : 3 ≤ n) (hb : 1 ≤ b) :
    let I := ExactSpecies.RSC_canonicalDefinitions.indexedRSC5Of ((FibonacciGearTransitions.fibExec n) ^ (2 * b))
    ExactSpecies.PseudoRSC_canonicalDefinitions.pseudoRankModelB I = 1 ∧
    ExactSpecies.PseudoRSC_canonicalDefinitions.pseudoRankModelA I =
      b * Topologies.Domains.ExactExponentDomains_PrimeEx.bigOmega (FibonacciGearTransitions.fibExec n) := by
  dsimp only
  set M := FibonacciGearTransitions.fibExec n
  have hM2 : 2 ≤ M := by
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 3 := ⟨n - 3, (Nat.sub_add_cancel hn).symm⟩
    have hf : FibonacciGearTransitions.fibExec (m + 3) =
        FibonacciGearTransitions.fibExec (m + 1) + FibonacciGearTransitions.fibExec (m + 2) := rfl
    have h1 := FibonacciGearTransitions.fibExec_pos_of_pos (Nat.succ_pos m)
    have h2 := FibonacciGearTransitions.fibExec_pos_of_pos (Nat.succ_pos (m + 1))
    show 2 ≤ FibonacciGearTransitions.fibExec (m + 3)
    linarith [hf, h1, h2]
  have hM1 : 1 ≤ M := by linarith [hM2]
  have h2b : 1 ≤ 2 * b := by linarith [hb]
  have hsupp := primeSupport_pow hM1 h2b
  set I := ExactSpecies.RSC_canonicalDefinitions.indexedRSC5Of (M ^ (2 * b))
  have hk0 : I.k = 0 := by
    dsimp only [I, ExactSpecies.RSC_canonicalDefinitions.indexedRSC5Of]
    rw [hsupp]
    refine Finset.sum_eq_zero fun p hp => ?_
    obtain ⟨hp_pr, _⟩ :=
      (Topologies.Domains.ExactExponentDomains_PrimeEx.mem_primeDivisorSupport_iff hM1).mp hp
    rw [eDepthExec_pow_prime hM1 hp_pr (2 * b), mul_assoc]
    exact (even_local_registers _).2.1
  have hell0 : I.ell = 0 := by
    dsimp only [I, ExactSpecies.RSC_canonicalDefinitions.indexedRSC5Of]
    rw [hsupp]
    refine Finset.sum_eq_zero fun p hp => ?_
    obtain ⟨hp_pr, _⟩ :=
      (Topologies.Domains.ExactExponentDomains_PrimeEx.mem_primeDivisorSupport_iff hM1).mp hp
    rw [eDepthExec_pow_prime hM1 hp_pr (2 * b), mul_assoc]
    exact (even_local_registers _).1
  have hB_eq : I.B = b * Topologies.Domains.ExactExponentDomains_PrimeEx.bigOmega M := by
    dsimp only [I, ExactSpecies.RSC_canonicalDefinitions.indexedRSC5Of]
    unfold Topologies.Domains.ExactExponentDomains_PrimeEx.bigOmega
      ExactSpecies.PrimeEX.DehydratingPrimeEx.primeSupportFinset at hsupp ⊢
    rw [hsupp, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    obtain ⟨hp_pr, _⟩ :=
      (Topologies.Domains.ExactExponentDomains_PrimeEx.mem_primeDivisorSupport_iff hM1).mp hp
    rw [eDepthExec_pow_prime hM1 hp_pr (2 * b), mul_assoc]
    exact (even_local_registers _).2.2
  have hΩ_pos : 1 ≤ Topologies.Domains.ExactExponentDomains_PrimeEx.bigOmega M := by
    have hm_pr : Nat.Prime M.minFac := Nat.minFac_prime (by linarith [hM2])
    have hm_mem : M.minFac ∈ Topologies.Domains.ExactExponentDomains_PrimeEx.primeDivisorSupport M :=
      (Topologies.Domains.ExactExponentDomains_PrimeEx.mem_primeDivisorSupport_iff hM1).mpr
        ⟨hm_pr, Nat.minFac_dvd M⟩
    have he_pos : 1 ≤ Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec M M.minFac := by
      obtain ⟨_, hnot⟩ :=
        Topologies.Domains.ExactExponentDomains_PrimeEx.eDepthExec_spec hM1 hm_pr.two_le
      by_contra h0
      rw [Nat.eq_zero_of_not_pos h0, zero_add, pow_one] at hnot
      exact hnot (Nat.minFac_dvd M)
    exact he_pos.trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hm_mem)
  have hB_pos : 1 ≤ I.B := by
    rw [hB_eq]
    exact Nat.mul_pos hb hΩ_pos
  refine ⟨?_, ?_⟩
  · unfold ExactSpecies.PseudoRSC_canonicalDefinitions.pseudoRankModelB
      Topologies.Domains.NaturalNumbers.natMin
    rw [hk0, hell0, add_zero, zero_add, add_zero, Nat.sub_eq_zero_of_le hB_pos, Nat.sub_zero]
  · unfold ExactSpecies.PseudoRSC_canonicalDefinitions.pseudoRankModelA
    rw [hk0, hell0, hB_eq]
    ring

end

end ExactFlickerTheorem.FlickerWaveform.Evolution.PseudoFibonacciGearTransitions
