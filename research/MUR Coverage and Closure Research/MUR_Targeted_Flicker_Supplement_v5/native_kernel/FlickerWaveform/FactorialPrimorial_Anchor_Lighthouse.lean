module

public import FlickerWaveform.PrefixCoset_Definition
public import PrimePulseGenerator.FactorialPrimorialGeneratorSource

set_option autoImplicit false

namespace ExactFlickerTheorem.FlickerWaveform.FactorialPrimorial_Anchor_Lighthouse

@[expose] public section

/-- Primorial Lighthouse `L_prim(N) = primorialUpTo N` and Factorial Lighthouse `L_fact(N) = factorialExec N`. -/
def primorialLighthouse (N : ℕ) : ℕ :=
  PrimePulseGenerator.FactorialPrimorialGeneratorSource.primorialUpTo N

def factorialLighthouse (N : ℕ) : ℕ :=
  PrimePulseGenerator.FactorialPrimorialGeneratorSource.factorialExec N

/-- Dipole mirror window `[A - k, A + k]` centered at a Lighthouse anchor `A`. -/
def lighthouseDipolePair (A k : ℕ) : ℕ × ℕ := (A - k, A + k)

/-- **Expanded Zero-Phase Next-Prime Lighthouse `A*(N, q) = q * N!` (`P(n+1)` Version 8):**
    Preserves the composite multiplier `Γ_N = N! / N#` (`q * (Γ_N * W) = Γ_N * (q * W)`). -/
def expandedZeroPhaseLighthouse (N q : ℕ) : ℕ :=
  q * factorialLighthouse N

/-- **Part III §7 Factorial Prefix Polynomial `P_{m!}^{(W)}(x) = P_W(x) * ∑_{c=0}^{Γ_m - 1} x^{cW}`:**
    Contrasts factorial expansion `W → m!` (replicates without new prime filter) against primorial `W → qW` (replicates + filters by `q`). -/
noncomputable def factorialPrefixPoly (m : ℕ) : Polynomial ℤ :=
  let W := primorialLighthouse m
  let gamma := factorialLighthouse m / W
  PrimePulseGenerator.PrimeWavePulseGeneratorSource.P_poly W *
    PrimePulseGenerator.PrimeWavePulseGeneratorSource.R_poly W gamma

/-- **`2026-10-12` §8.3 Coprime Prefix Count `C_W(x)` & Raw vs. First-Owner Wave Strike Counts (`H_q(j)` vs. `D_q(j)`):** -/
def coprimePrefixCount (W x : ℕ) : ℕ :=
  ((Finset.Icc 1 x).filter (fun n => Nat.Coprime n W)).card

def waveExternalStrikeCount (A W q j : ℕ) : ℕ :=
  ((Finset.Ico (j * A) ((j + 1) * A)).filter (fun n => Nat.Coprime n W ∧ q ∣ n)).card

def firstOwnerWaveCount (A W q j : ℕ) : ℕ :=
  ((Finset.Ico (j * A) ((j + 1) * A)).filter
    (fun n => 2 ≤ n ∧ ¬ Nat.Prime n ∧ Nat.Coprime n W ∧ n.minFac = q)).card

private theorem coprime_prod_right_finset {s : Finset ℕ} {a : ℕ}
    (h : ∀ p ∈ s, Nat.Coprime a p) : Nat.Coprime a (∏ p ∈ s, p) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert b t hb ih =>
    rw [Finset.prod_insert hb]
    exact Nat.Coprime.mul_right (h b (Finset.mem_insert_self b t))
      (ih fun p hp => h p (Finset.mem_insert_of_mem hp))

private theorem coprime_of_mul_left_coprime {q m W : ℕ} (h : Nat.Coprime (q * m) W) :
    Nat.Coprime m W := by
  apply Nat.coprime_of_dvd'
  intro d _ hdm hdW
  exact h.gcd_eq_one ▸ Nat.dvd_gcd (dvd_mul_of_dvd_right hdm q) hdW

private theorem coprime_of_dvd_shift {B u W : ℕ} (hdvd : W ∣ B) :
    Nat.Coprime (B + u) W ↔ Nat.Coprime u W := by
  rcases hdvd with ⟨k, rfl⟩
  rw [Nat.mul_comm W k, Nat.add_comm (k * W) u, PrefixCoset_Definition.coprime_add_mul_self]

private theorem pairwise_coprime_finset_dvd {S : Finset ℕ} {M : ℕ}
    (hpr : ∀ p ∈ S, Nat.Prime p) (hdvd : ∀ p ∈ S, p ∣ M) :
    (∏ p ∈ S, p) ∣ M := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha_p : Nat.Prime a := hpr a (Finset.mem_insert_self a s)
    have hcop : Nat.Coprime a (∏ p ∈ s, p) :=
      coprime_prod_right_finset fun p hp =>
        (Nat.coprime_primes ha_p (hpr p (Finset.mem_insert_of_mem hp))).mpr (fun heq => ha (heq ▸ hp))
    exact hcop.mul_dvd_of_dvd_of_dvd (hdvd a (Finset.mem_insert_self a s))
      (ih (fun p hp => hpr p (Finset.mem_insert_of_mem hp))
        (fun p hp => hdvd p (Finset.mem_insert_of_mem hp)))

theorem primorialLighthouse_dvd_factorialLighthouse (N : ℕ) :
    primorialLighthouse N ∣ factorialLighthouse N := by
  unfold primorialLighthouse factorialLighthouse
    PrimePulseGenerator.FactorialPrimorialGeneratorSource.primorialUpTo
  apply pairwise_coprime_finset_dvd
  · intro p hp
    exact (PrimePulseGenerator.FactorialPrimorialGeneratorSource.mem_derivedGeneratorFinset_iff_prime.mp hp).2
  · intro p hp
    obtain ⟨hpN, hp_pr⟩ :=
      PrimePulseGenerator.FactorialPrimorialGeneratorSource.mem_derivedGeneratorFinset_iff_prime.mp hp
    exact (PrimePulseGenerator.FactorialPrimorialGeneratorSource.factorialExec_pos_and_dvd N).2
      p (by linarith [hp_pr.two_le]) hpN

/-- **Orthogonal Anchor-vs-Signature Guard (`2026-09-30` Full-Modular Lighthouse §§1–3):** -/
theorem primorial_zero_spine_vs_factorial_full_lighthouse {N m p : ℕ} :
    (Nat.Prime p → p ≤ N → primorialLighthouse N % p = 0) ∧
    (2 ≤ m → m ≤ N → factorialLighthouse N % m = 0) := by
  refine ⟨fun hp hpN => Nat.dvd_iff_mod_eq_zero.mp
    ((PrimePulseGenerator.FactorialPrimorialGeneratorSource.prime_dvd_primorialUpTo_iff hp).mpr hpN),
    fun hm2 hmN => Nat.dvd_iff_mod_eq_zero.mp
      ((PrimePulseGenerator.FactorialPrimorialGeneratorSource.factorialExec_pos_and_dvd N).2
        m (by linarith) hmN)⟩

private theorem n_le_factorialExec (N : ℕ) : N ≤ factorialLighthouse N := by
  cases N with
  | zero => simp [factorialLighthouse, PrimePulseGenerator.FactorialPrimorialGeneratorSource.factorialExec]
  | succ n =>
    exact Nat.le_mul_of_pos_right (n + 1)
      (PrimePulseGenerator.FactorialPrimorialGeneratorSource.factorialExec_pos_and_dvd n).1

private theorem n_lt_factorialExec_of_three_le {N : ℕ} (hN3 : 3 ≤ N) :
    N < factorialLighthouse N := by
  obtain ⟨k, rfl⟩ : ∃ k, N = k + 3 := ⟨N - 3, (Nat.sub_add_cancel hN3).symm⟩
  set f := PrimePulseGenerator.FactorialPrimorialGeneratorSource.factorialExec (k + 1)
  have hpos : 1 ≤ f := (PrimePulseGenerator.FactorialPrimorialGeneratorSource.factorialExec_pos_and_dvd (k + 1)).1
  have hgt1 : 1 < (k + 2) * f := by nlinarith
  show k + 3 < (k + 3) * ((k + 2) * f)
  exact lt_mul_of_one_lt_right (by linarith) hgt1

/-- **`2026-10-12` §§0 & 10.1 Two-Regime Lighthouse Number-Line Bisection (`[0, A) ⊔ ⨆_{j ≥ 1} [jA, (j+1)A)`):** -/
theorem two_regime_lighthouse_numberLine_bisection {N n : ℕ} (hN : 2 ≤ N) :
    let A := factorialLighthouse N
    let W := primorialLighthouse N
    (n < A ∨ (1 ≤ n / A ∧ n ∈ Finset.Ico ((n / A) * A) (((n / A) + 1) * A))) ∧
    (∀ p : ℕ, Nat.Prime p → p ≤ N → (3 ≤ N → p < A) ∧ p ≤ A ∧ ¬ Nat.Coprime p W) ∧
    (A ≤ n → Nat.Coprime n W → ¬ Nat.Prime n → N < n.minFac) := by
  dsimp only
  set A := factorialLighthouse N
  set W := primorialLighthouse N
  have hA2 : 2 ≤ A := le_trans hN (n_le_factorialExec N)
  have hA_pos : 0 < A := by linarith
  refine ⟨?_, ?_, ?_⟩
  · rcases lt_or_ge n A with hlt | hge
    · exact Or.inl hlt
    · right
      refine ⟨Nat.div_pos hge hA_pos, Finset.mem_Ico.mpr ⟨?_, ?_⟩⟩
      · rw [mul_comm]
        exact Nat.le.intro (Nat.div_add_mod n A)
      · have hdm := Nat.div_add_mod n A
        have hlt := Nat.mod_lt n hA_pos
        have hexp : (n / A + 1) * A = A * (n / A) + A := by ring
        linarith
  · intro p hp hpN
    refine ⟨fun hN3 => lt_of_le_of_lt hpN (n_lt_factorialExec_of_three_le hN3),
      le_trans hpN (n_le_factorialExec N), fun hcop => ?_⟩
    have hdvd : p ∣ W :=
      (PrimePulseGenerator.FactorialPrimorialGeneratorSource.prime_dvd_primorialUpTo_iff hp).mpr hpN
    exact hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd (dvd_refl p) hdvd)
  · intro hAn hcop _hnp
    have hn2 : 2 ≤ n := le_trans hA2 hAn
    have hm_pr : Nat.Prime n.minFac := Nat.minFac_prime (by linarith)
    by_contra hle
    have hdvdW : n.minFac ∣ W :=
      (PrimePulseGenerator.FactorialPrimorialGeneratorSource.prime_dvd_primorialUpTo_iff hm_pr).mpr
        (Nat.le_of_not_gt hle)
    exact hm_pr.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd (Nat.minFac_dvd n) hdvdW)

private theorem count_mod_eq_in_range (γ q r : ℕ) (hq : 0 < q) (hr : r < q) :
    γ / q ≤ ((Finset.range γ).filter (fun c => c % q = r)).card ∧
    ((Finset.range γ).filter (fun c => c % q = r)).card ≤ γ / q + 1 := by
  set S := (Finset.range γ).filter (fun c => c % q = r)
  refine ⟨?_, ?_⟩
  · have hinj : Function.Injective (fun k : ℕ => k * q + r) :=
      fun _ _ h => Nat.eq_of_mul_eq_mul_right hq (Nat.add_right_cancel h)
    calc
      γ / q = (Finset.range (γ / q)).card := (Finset.card_range _).symm
      _ = ((Finset.range (γ / q)).image (fun k => k * q + r)).card :=
          (Finset.card_image_of_injective _ hinj).symm
      _ ≤ S.card := by
          apply Finset.card_le_card
          intro x hx
          obtain ⟨k, hk_mem, rfl⟩ := Finset.mem_image.mp hx
          have hk_lt : k < γ / q := Finset.mem_range.mp hk_mem
          refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩
          · have h1 : (k + 1) * q ≤ (γ / q) * q :=
              Nat.mul_le_mul_right q (Nat.succ_le_of_lt hk_lt)
            have h2 : (γ / q) * q ≤ γ := Nat.div_mul_le_self γ q
            have h3 : (k + 1) * q = k * q + q := by ring
            linarith
          · rw [Nat.add_comm (k * q) r, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]
  · have hinjOn : Set.InjOn (fun c : ℕ => c / q) (S : Set ℕ) := by
      intro c₁ hc₁ c₂ hc₂ hdiv
      dsimp only at hdiv
      have hm₁ : c₁ % q = r := (Finset.mem_filter.mp hc₁).2
      have hm₂ : c₂ % q = r := (Finset.mem_filter.mp hc₂).2
      rw [← Nat.div_add_mod c₁ q, ← Nat.div_add_mod c₂ q, hdiv, hm₁, hm₂]
    calc
      S.card = (S.image (fun c => c / q)).card := (Finset.card_image_of_injOn hinjOn).symm
      _ ≤ (Finset.range (γ / q + 1)).card := by
          apply Finset.card_le_card
          intro k hk
          obtain ⟨c, hc_mem, rfl⟩ := Finset.mem_image.mp hk
          have hc_lt : c < γ := Finset.mem_range.mp (Finset.mem_filter.mp hc_mem).1
          exact Finset.mem_range.mpr
            (Nat.lt_succ_of_le (Nat.div_le_div_right (c := q) (le_of_lt hc_lt)))
      _ = γ / q + 1 := Finset.card_range _

private theorem dvd_step_iff_mod_eq {W q B : ℕ} (hq : 0 < q) (hcop : Nat.Coprime q W) :
    ∃ r < q, ∀ c' : ℕ, (q ∣ B + c' * W ↔ c' % q = r) := by
  let invW : ℤ := Nat.gcdA W q
  let target : ℤ := (-(B : ℤ) * invW) % (q : ℤ)
  have hqZ : (0 : ℤ) < q := by exact_mod_cast hq
  have ht_nonneg : 0 ≤ target := Int.emod_nonneg _ hqZ.ne'
  have ht_lt : target < q := Int.emod_lt_of_pos _ hqZ
  have hcast : (target.toNat : ℤ) = target := Int.toNat_of_nonneg ht_nonneg
  refine ⟨target.toNat, by exact_mod_cast (hcast.symm ▸ ht_lt), fun c' => ?_⟩
  have hInv : (W : ℤ) * invW ≡ 1 [ZMOD (q : ℤ)] := by
    simpa [invW, hcop.symm.gcd_eq_one] using Int.gcd_a_modEq W q
  have hTarget : target ≡ -(B : ℤ) * invW [ZMOD (q : ℤ)] := Int.mod_modEq _ _
  rw [← Int.natCast_dvd_natCast]
  push_cast
  rw [← Int.modEq_zero_iff_dvd]
  constructor
  · intro hmod
    have h1 : (c' : ℤ) * W ≡ -(B : ℤ) [ZMOD (q : ℤ)] := by
      simpa [add_assoc] using hmod.add_right (-(B : ℤ))
    have h5 : (c' : ℤ) ≡ target [ZMOD (q : ℤ)] := by
      calc
        (c' : ℤ) ≡ (c' : ℤ) * ((W : ℤ) * invW) [ZMOD (q : ℤ)] := by
          simpa using (hInv.mul_left (c' : ℤ)).symm
        _ = ((c' : ℤ) * W) * invW := by ring
        _ ≡ (-(B : ℤ)) * invW [ZMOD (q : ℤ)] := h1.mul_right invW
        _ ≡ target [ZMOD (q : ℤ)] := hTarget.symm
    have hrem : ((c' % q : ℕ) : ℤ) = (target.toNat : ℤ) := by
      rw [hcast]
      change (c' : ℤ) % (q : ℤ) = target % (q : ℤ) at h5
      rw [Int.emod_eq_of_lt ht_nonneg ht_lt] at h5
      exact_mod_cast h5
    exact Int.ofNat.inj hrem
  · intro hc_mod
    have hcZ : (c' : ℤ) ≡ target [ZMOD (q : ℤ)] := by
      change (c' : ℤ) % (q : ℤ) = target % (q : ℤ)
      rw [Int.emod_eq_of_lt ht_nonneg ht_lt, ← hcast]
      exact_mod_cast hc_mod
    have h1 : (c' : ℤ) * W ≡ (-(B : ℤ) * invW) * W [ZMOD (q : ℤ)] :=
      (hcZ.trans hTarget).mul_right W
    have h2 : (-(B : ℤ) * invW) * W ≡ -(B : ℤ) [ZMOD (q : ℤ)] := by
      calc
        (-(B : ℤ) * invW) * W = -(B : ℤ) * ((W : ℤ) * invW) := by ring
        _ ≡ -(B : ℤ) * 1 [ZMOD (q : ℤ)] := hInv.mul_left (-(B : ℤ))
        _ = -(B : ℤ) := mul_one _
    simpa using ((h1.trans h2).add_left (B : ℤ))

private theorem waveExternalStrikeCount_eq_sum_units {A W q j : ℕ}
    (hW : 1 ≤ W) (hdvd : W ∣ A) :
    let γ := A / W
    waveExternalStrikeCount A W q j =
      ∑ u ∈ Topologies.ModularTopologies.unitResidueFinset W,
        ((Finset.range γ).filter (fun c => q ∣ j * A + c * W + u)).card := by
  dsimp only
  set γ := A / W
  have hA_eq : γ * W = A := Nat.div_mul_cancel hdvd
  unfold waveExternalStrikeCount
  rw [← Finset.card_sigma]
  apply Finset.card_bij (fun n _ => ⟨(n - j * A) % W, (n - j * A) / W⟩)
  · intro n hn
    obtain ⟨hn_ico, hcop, hqdvd⟩ := Finset.mem_filter.mp hn
    obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hn_ico
    have hd_lt : n - j * A < γ * W := by
      rw [hA_eq]
      have hexp : (j + 1) * A = j * A + A := by ring
      exact Nat.sub_lt_left_of_lt_add hlo (hexp ▸ hhi)
    have hn_decomp : j * A + ((n - j * A) / W) * W + (n - j * A) % W = n := by
      have h1 : ((n - j * A) / W) * W + (n - j * A) % W = n - j * A := by
        rw [mul_comm, Nat.div_add_mod]
      linarith [Nat.add_sub_of_le hlo]
    rw [Finset.mem_sigma]
    refine ⟨?_, ?_⟩
    · unfold Topologies.ModularTopologies.unitResidueFinset
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hW), ?_⟩
      rw [← hn_decomp] at hcop
      have hW_dvd : W ∣ j * A + ((n - j * A) / W) * W :=
        dvd_add (dvd_mul_of_dvd_right hdvd j) (dvd_mul_left W _)
      exact (coprime_of_dvd_shift hW_dvd).mp hcop
    · refine Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr ((Nat.div_lt_iff_lt_mul hW).mpr hd_lt), by dsimp only; rwa [hn_decomp]⟩
  · intro n₁ hn₁ n₂ hn₂ heq
    have hlo₁ : j * A ≤ n₁ := (Finset.mem_Ico.mp (Finset.mem_filter.mp hn₁).1).1
    have hlo₂ : j * A ≤ n₂ := (Finset.mem_Ico.mp (Finset.mem_filter.mp hn₂).1).1
    have hrem : (n₁ - j * A) % W = (n₂ - j * A) % W := congrArg Sigma.fst heq
    have hdiv : (n₁ - j * A) / W = (n₂ - j * A) / W :=
      congrArg (fun p : (_ : ℕ) × ℕ => p.2) heq
    have hd : n₁ - j * A = n₂ - j * A := by
      rw [← Nat.div_add_mod (n₁ - j * A) W, ← Nat.div_add_mod (n₂ - j * A) W, hdiv, hrem]
    linarith [Nat.sub_add_cancel hlo₁, Nat.sub_add_cancel hlo₂]
  · rintro ⟨u, c⟩ hmem
    rw [Finset.mem_sigma] at hmem
    obtain ⟨hu_mem, hc_mem⟩ := hmem
    unfold Topologies.ModularTopologies.unitResidueFinset at hu_mem
    obtain ⟨hu_lt_mem, hu_cop⟩ := Finset.mem_filter.mp hu_mem
    have hu_lt : u < W := Finset.mem_range.mp hu_lt_mem
    obtain ⟨hc_lt_mem, hqdvd⟩ := Finset.mem_filter.mp hc_mem
    have hc_lt : c < γ := Finset.mem_range.mp hc_lt_mem
    set n := j * A + c * W + u
    have hn_sub : n - j * A = c * W + u := by
      dsimp only [n]; rw [add_assoc, Nat.add_sub_cancel_left]
    refine ⟨n, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by dsimp [n]; linarith, ?_⟩, ?_, hqdvd⟩, ?_⟩
    · dsimp only [n]
      have h1 : (c + 1) * W ≤ γ * W := Nat.mul_le_mul_right W (Nat.succ_le_of_lt hc_lt)
      have h2 : (c + 1) * W = c * W + W := by ring
      have h3 : (j + 1) * A = j * A + γ * W := by rw [hA_eq]; ring
      linarith
    · exact (coprime_of_dvd_shift (dvd_add (dvd_mul_of_dvd_right hdvd j) (dvd_mul_left W c))).mpr hu_cop
    · apply Sigma.ext
      · rw [hn_sub, Nat.add_comm (c * W) u, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hu_lt]
      · apply heq_of_eq
        rw [hn_sub, Nat.add_comm (c * W) u, Nat.add_mul_div_right u c hW,
          Nat.div_eq_zero_iff.mpr (Or.inr hu_lt), zero_add]

private theorem eq_of_mod_eq_in_Ico {P M a b : ℕ}
    (ha_lo : M ≤ a) (_ha_hi : a < M + P) (hb_hi : b < M + P)
    (hmod : a % P = b % P) (hle : a ≤ b) : a = b := by
  have hdiff_lt : b - a < P := by
    have : (b - a) + a = b := Nat.sub_add_cancel hle
    linarith
  have hdvd_diff : P ∣ b - a := by
    have h1 := Nat.div_add_mod a P
    have h2 := Nat.div_add_mod b P
    have hq_le : a / P ≤ b / P := Nat.div_le_div_right hle
    refine ⟨b / P - a / P, ?_⟩
    rw [Nat.mul_sub_left_distrib]
    apply Nat.sub_eq_of_eq_add
    linarith [Nat.sub_add_cancel (Nat.mul_le_mul_left P hq_le)]
  rcases eq_or_lt_of_le (Nat.zero_le (b - a)) with h0 | hpos
  · exact le_antisymm hle (Nat.sub_eq_zero_iff_le.mp h0.symm)
  · exact absurd (Nat.le_of_dvd hpos hdvd_diff) (not_le_of_gt hdiff_lt)

private theorem card_periodic_qW_block {W q M : ℕ} (hq : 0 < q) (hcop : Nat.Coprime q W) :
    ((Finset.Ico M (M + q * W)).filter (fun n => Nat.Coprime n W ∧ q ∣ n)).card =
      Nat.totient W := by
  rw [← PrefixCoset_Definition.unitResidueFinset_card_eq_totient W]
  by_cases hW0 : W = 0
  · subst hW0; simp [Topologies.ModularTopologies.unitResidueFinset]
  have hW_pos : 0 < W := Nat.pos_of_ne_zero hW0
  have hP : 0 < q * W := Nat.mul_pos hq hW_pos
  have h_mod_bij :
      ((Finset.Ico M (M + q * W)).filter (fun n => Nat.Coprime n W ∧ q ∣ n)).card =
        ((Finset.range (q * W)).filter (fun r => Nat.Coprime r W ∧ q ∣ r)).card := by
    apply Finset.card_bij (fun n _ => n % (q * W))
    · intro n hn
      obtain ⟨_, hcop_n, hq_n⟩ := Finset.mem_filter.mp hn
      have hdm := Nat.div_add_mod n (q * W)
      have hW_dvd : W ∣ (q * W) * (n / (q * W)) := dvd_mul_of_dvd_left (dvd_mul_left W q) _
      have hq_part : q ∣ (q * W) * (n / (q * W)) := dvd_mul_of_dvd_left (dvd_mul_right q W) _
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt n hP),
        (coprime_of_dvd_shift hW_dvd).mp (hdm.symm ▸ hcop_n),
        (Nat.dvd_add_right hq_part).mp (hdm.symm ▸ hq_n)⟩
    · intro n₁ hn₁ n₂ hn₂ hmod
      obtain ⟨hlo₁, hhi₁⟩ := Finset.mem_Ico.mp (Finset.mem_filter.mp hn₁).1
      obtain ⟨hlo₂, hhi₂⟩ := Finset.mem_Ico.mp (Finset.mem_filter.mp hn₂).1
      rcases le_total n₁ n₂ with hle | hle
      · exact eq_of_mod_eq_in_Ico hlo₁ hhi₁ hhi₂ hmod hle
      · exact (eq_of_mod_eq_in_Ico hlo₂ hhi₂ hhi₁ hmod.symm hle).symm
    · intro r hr
      obtain ⟨hr_mem, hr_cop, hr_qdvd⟩ := Finset.mem_filter.mp hr
      have hr_lt : r < q * W := Finset.mem_range.mp hr_mem
      set P_val := q * W
      set offset := (r + P_val - M % P_val) % P_val
      have hoff_lt : offset < P_val := Nat.mod_lt _ hP
      have hn_mod : (M + offset) % P_val = r := by
        have hM_lt : M % P_val < P_val := Nat.mod_lt M hP
        have h1 : (M + offset) % P_val = (M % P_val + (r + P_val - M % P_val)) % P_val := by
          dsimp only [offset]
          rw [Nat.add_mod_mod, Nat.mod_add_mod]
        have h2 : M % P_val + (r + P_val - M % P_val) = r + P_val := by
          linarith [Nat.sub_add_cancel (by linarith : M % P_val ≤ r + P_val)]
        rw [h1, h2, Nat.add_mod_right, Nat.mod_eq_of_lt hr_lt]
      have hdm := Nat.div_add_mod (M + offset) P_val
      rw [hn_mod] at hdm
      refine ⟨M + offset, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by linarith, by linarith⟩, ?_, ?_⟩, hn_mod⟩
      · exact hdm ▸ (coprime_of_dvd_shift (dvd_mul_of_dvd_left (dvd_mul_left W q) _)).mpr hr_cop
      · exact hdm ▸ dvd_add (dvd_mul_of_dvd_left (dvd_mul_right q W) _) hr_qdvd
  rw [h_mod_bij]
  apply Finset.card_bij (fun r _ => r / q)
  · intro r hr
    obtain ⟨hr_lt_mem, hr_cop, hr_qdvd⟩ := Finset.mem_filter.mp hr
    have hr_lt : r < q * W := Finset.mem_range.mp hr_lt_mem
    have hr_eq : q * (r / q) = r := Nat.mul_div_cancel' hr_qdvd
    unfold Topologies.ModularTopologies.unitResidueFinset
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (lt_of_mul_lt_mul_left (hr_eq.symm ▸ hr_lt) (Nat.zero_le q)),
       coprime_of_mul_left_coprime (hr_eq.symm ▸ hr_cop)⟩
  · intro r₁ hr₁ r₂ hr₂ hdiv
    rw [← Nat.mul_div_cancel' (Finset.mem_filter.mp hr₁).2.2,
        ← Nat.mul_div_cancel' (Finset.mem_filter.mp hr₂).2.2, hdiv]
  · intro u hu
    unfold Topologies.ModularTopologies.unitResidueFinset at hu
    obtain ⟨hu_lt_mem, hu_cop⟩ := Finset.mem_filter.mp hu
    exact ⟨q * u, Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.mul_lt_mul_of_pos_left (Finset.mem_range.mp hu_lt_mem) hq),
       Nat.Coprime.mul_left hcop hu_cop, dvd_mul_right q u⟩, Nat.mul_div_cancel_left u hq⟩

/-- **`2026-10-12` §8.3 External Prime Wave-Strike Prefix Difference, Remainder Bound & Period-`q` Sum Conservation:** -/
theorem waveExternalStrikeCount_prefix_diff_and_period_sum {A W q j : ℕ}
    (hW : 1 ≤ W) (hA : W ≤ A) (hdvd : W ∣ A) (hq2 : 2 ≤ q) (hcop : Nat.Coprime q W) (hj1 : 1 ≤ j) :
    let γ := A / W
    waveExternalStrikeCount A W q j =
      coprimePrefixCount W (((j + 1) * A - 1) / q) - coprimePrefixCount W ((j * A - 1) / q) ∧
    (γ / q) * Nat.totient W ≤ waveExternalStrikeCount A W q j ∧
    waveExternalStrikeCount A W q j ≤ (γ / q + 1) * Nat.totient W ∧
    (∑ s ∈ Finset.range q, waveExternalStrikeCount A W q (j + s)) = γ * Nat.totient W ∧
    firstOwnerWaveCount A W q j ≤ waveExternalStrikeCount A W q j := by
  dsimp only
  set γ := A / W
  have hq_pos : 0 < q := by linarith
  have hjA_pos : 1 ≤ j * A := Nat.mul_le_mul hj1 (le_trans hW hA)
  have h_part1 :
      waveExternalStrikeCount A W q j =
        coprimePrefixCount W (((j + 1) * A - 1) / q) - coprimePrefixCount W ((j * A - 1) / q) := by
    set lo_m := (j * A - 1) / q
    set hi_m := ((j + 1) * A - 1) / q
    have hlo_le_hi : lo_m ≤ hi_m :=
      Nat.div_le_div_right (Nat.sub_le_sub_right (Nat.mul_le_mul_right A (Nat.le_succ j)) 1)
    have h_bij :
        waveExternalStrikeCount A W q j =
          ((Finset.Icc (lo_m + 1) hi_m).filter (fun m => Nat.Coprime m W)).card := by
      unfold waveExternalStrikeCount
      apply Finset.card_bij (fun n _ => n / q)
      · intro n hn
        obtain ⟨hn_ico, hn_cop, hq_n⟩ := Finset.mem_filter.mp hn
        obtain ⟨hn_lo, hn_hi⟩ := Finset.mem_Ico.mp hn_ico
        have hn_eq : q * (n / q) = n := Nat.mul_div_cancel' hq_n
        refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩,
          coprime_of_mul_left_coprime (hn_eq.symm ▸ hn_cop)⟩
        · by_contra hle
          have hmul_le : q * (n / q) ≤ q * lo_m :=
            Nat.mul_le_mul_left q (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hle))
          have hqlo : q * lo_m ≤ j * A - 1 := Nat.mul_div_le (j * A - 1) q
          linarith [Nat.sub_add_cancel hjA_pos]
        · exact (Nat.le_div_iff_mul_le hq_pos).mpr
            (by rw [mul_comm, hn_eq]; exact Nat.le_sub_one_of_lt hn_hi)
      · intro n₁ hn₁ n₂ hn₂ hdiv
        rw [← Nat.mul_div_cancel' (Finset.mem_filter.mp hn₁).2.2,
            ← Nat.mul_div_cancel' (Finset.mem_filter.mp hn₂).2.2, hdiv]
      · intro m hm
        obtain ⟨hm_icc, hm_cop⟩ := Finset.mem_filter.mp hm
        obtain ⟨hm_lo, hm_hi⟩ := Finset.mem_Icc.mp hm_icc
        refine ⟨q * m, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨?_, ?_⟩,
          Nat.Coprime.mul_left hcop hm_cop, dvd_mul_right q m⟩, Nat.mul_div_cancel_left m hq_pos⟩
        · have hlt : j * A - 1 < m * q := (Nat.div_lt_iff_lt_mul hq_pos).mp hm_lo
          linarith [Nat.sub_add_cancel hjA_pos, mul_comm q m]
        · have hle : m * q ≤ (j + 1) * A - 1 := (Nat.le_div_iff_mul_le hq_pos).mp hm_hi
          have hpos2 : 1 ≤ (j + 1) * A := by linarith
          linarith [Nat.sub_add_cancel hpos2, mul_comm q m]
    rw [h_bij]
    unfold coprimePrefixCount
    have h_sdiff :
        (Finset.Icc (lo_m + 1) hi_m).filter (fun m => Nat.Coprime m W) =
          ((Finset.Icc 1 hi_m).filter (fun m => Nat.Coprime m W)) \
            ((Finset.Icc 1 lo_m).filter (fun m => Nat.Coprime m W)) := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_Icc]
      constructor
      · intro h
        exact ⟨⟨⟨by linarith [h.1.1], h.1.2⟩, h.2⟩, fun h' => by linarith [h.1.1, h'.1.2]⟩
      · intro h
        refine ⟨⟨?_, h.1.1.2⟩, h.1.2⟩
        by_contra hlt
        exact h.2 ⟨⟨h.1.1.1, by linarith⟩, h.1.2⟩
    have h_sub :
        (Finset.Icc 1 lo_m).filter (fun m => Nat.Coprime m W) ⊆
          (Finset.Icc 1 hi_m).filter (fun m => Nat.Coprime m W) := by
      intro m hm
      rw [Finset.mem_filter, Finset.mem_Icc] at hm ⊢
      exact ⟨⟨hm.1.1, le_trans hm.1.2 hlo_le_hi⟩, hm.2⟩
    rw [h_sdiff, Finset.card_sdiff_of_subset h_sub]
  have h_bounds :
      (γ / q) * Nat.totient W ≤ waveExternalStrikeCount A W q j ∧
      waveExternalStrikeCount A W q j ≤ (γ / q + 1) * Nat.totient W := by
    rw [waveExternalStrikeCount_eq_sum_units hW hdvd]
    have hcard_tot := PrefixCoset_Definition.unitResidueFinset_card_eq_totient W
    have h_each : ∀ u ∈ Topologies.ModularTopologies.unitResidueFinset W,
        γ / q ≤ ((Finset.range γ).filter (fun c => q ∣ j * A + c * W + u)).card ∧
        ((Finset.range γ).filter (fun c => q ∣ j * A + c * W + u)).card ≤ γ / q + 1 := by
      intro u _
      obtain ⟨r_u, hr_lt, hiff⟩ := dvd_step_iff_mod_eq (B := j * A + u) hq_pos hcop
      have hfilt :
          (Finset.range γ).filter (fun c => q ∣ j * A + c * W + u) =
            (Finset.range γ).filter (fun c => c % q = r_u) := by
        ext c
        simp only [Finset.mem_filter]
        refine and_congr_right fun _ => ?_
        have hcomm : j * A + c * W + u = (j * A + u) + c * W := by ring
        rw [hcomm, hiff c]
      rw [hfilt]
      exact count_mod_eq_in_range γ q r_u hq_pos hr_lt
    refine ⟨?_, ?_⟩
    · calc
        (γ / q) * Nat.totient W
            = ∑ _u ∈ Topologies.ModularTopologies.unitResidueFinset W, (γ / q) := by
              rw [Finset.sum_const, smul_eq_mul, hcard_tot, mul_comm]
        _ ≤ _ := Finset.sum_le_sum fun u hu => (h_each u hu).1
    · calc
        _ ≤ ∑ _u ∈ Topologies.ModularTopologies.unitResidueFinset W, (γ / q + 1) :=
            Finset.sum_le_sum fun u hu => (h_each u hu).2
        _ = (γ / q + 1) * Nat.totient W := by
            rw [Finset.sum_const, smul_eq_mul, hcard_tot, mul_comm]
  have h_sum_q :
      (∑ s ∈ Finset.range q, waveExternalStrikeCount A W q (j + s)) = γ * Nat.totient W := by
    have h_union_waves : ∀ k : ℕ,
        (∑ s ∈ Finset.range k, waveExternalStrikeCount A W q (j + s)) =
          ((Finset.Ico (j * A) ((j + k) * A)).filter (fun n => Nat.Coprime n W ∧ q ∣ n)).card := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, ih]
        unfold waveExternalStrikeCount
        have h_disj :
            Disjoint
              ((Finset.Ico (j * A) ((j + k) * A)).filter (fun n => Nat.Coprime n W ∧ q ∣ n))
              ((Finset.Ico ((j + k) * A) ((j + k + 1) * A)).filter (fun n => Nat.Coprime n W ∧ q ∣ n)) := by
          apply Finset.disjoint_left.mpr
          intro x hx₁ hx₂
          linarith [(Finset.mem_Ico.mp (Finset.mem_filter.mp hx₁).1).2,
                    (Finset.mem_Ico.mp (Finset.mem_filter.mp hx₂).1).1]
        rw [← Finset.card_union_of_disjoint h_disj]
        congr 1
        rw [← Finset.filter_union, Finset.Ico_union_Ico_eq_Ico
          (Nat.mul_le_mul_right A (Nat.le_add_right j k))
          (Nat.mul_le_mul_right A (Nat.le_succ (j + k))), Nat.add_succ j k]
    rw [h_union_waves q]
    have hA_eq : γ * W = A := Nat.div_mul_cancel hdvd
    have hlen : (j + q) * A = j * A + γ * (q * W) := by rw [← hA_eq]; ring
    rw [hlen]
    have h_blocks : ∀ m : ℕ,
        ((Finset.Ico (j * A) (j * A + m * (q * W))).filter (fun n => Nat.Coprime n W ∧ q ∣ n)).card =
          m * Nat.totient W := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        have hsplit : j * A + (m + 1) * (q * W) = (j * A + m * (q * W)) + q * W := by ring
        rw [hsplit]
        have h_disj :
            Disjoint
              ((Finset.Ico (j * A) (j * A + m * (q * W))).filter (fun n => Nat.Coprime n W ∧ q ∣ n))
              ((Finset.Ico (j * A + m * (q * W)) ((j * A + m * (q * W)) + q * W)).filter
                (fun n => Nat.Coprime n W ∧ q ∣ n)) := by
          apply Finset.disjoint_left.mpr
          intro x hx₁ hx₂
          linarith [(Finset.mem_Ico.mp (Finset.mem_filter.mp hx₁).1).2,
                    (Finset.mem_Ico.mp (Finset.mem_filter.mp hx₂).1).1]
        have h_uni :
            ((Finset.Ico (j * A) (j * A + m * (q * W))).filter (fun n => Nat.Coprime n W ∧ q ∣ n)) ∪
            ((Finset.Ico (j * A + m * (q * W)) ((j * A + m * (q * W)) + q * W)).filter
              (fun n => Nat.Coprime n W ∧ q ∣ n)) =
            (Finset.Ico (j * A) ((j * A + m * (q * W)) + q * W)).filter
              (fun n => Nat.Coprime n W ∧ q ∣ n) := by
          rw [← Finset.filter_union, Finset.Ico_union_Ico_eq_Ico (Nat.le_add_right _ _) (Nat.le_add_right _ _)]
        rw [← h_uni, Finset.card_union_of_disjoint h_disj, ih,
          card_periodic_qW_block hq_pos hcop, Nat.succ_mul]
    exact h_blocks γ
  have h_owner_le : firstOwnerWaveCount A W q j ≤ waveExternalStrikeCount A W q j := by
    unfold firstOwnerWaveCount waveExternalStrikeCount
    apply Finset.card_le_card
    intro n hn
    obtain ⟨hn_ico, _, _, hcop_n, hmin⟩ := Finset.mem_filter.mp hn
    exact Finset.mem_filter.mpr ⟨hn_ico, hcop_n, hmin ▸ Nat.minFac_dvd n⟩
  exact ⟨h_part1, h_bounds.1, h_bounds.2, h_sum_q, h_owner_le⟩

theorem lighthouse_dipole_simultaneous_divisibility {A k d : ℕ}
    (hk : k ≤ A) (hdA : d ∣ A) :
    d ∣ (A - k) ↔ d ∣ (A + k) := by
  have hd_sub_iff : d ∣ (A - k) ↔ d ∣ k := by
    refine ⟨fun hsub => ?_, fun hdk => Nat.dvd_sub hdA hdk⟩
    have hsum : (A - k) + k = A := Nat.sub_add_cancel hk
    have hdA' : d ∣ (A - k) + k := by rwa [hsum]
    exact (Nat.dvd_add_right hsub).mp hdA'
  rw [hd_sub_iff, Nat.dvd_add_right hdA]

theorem lighthouse_dipole_prime_free_corridor {N k : ℕ} (hk2 : 2 ≤ k) (hkN : k ≤ N) :
    ¬ Nat.Prime (factorialLighthouse N + k) ∧
    (2 * k < factorialLighthouse N → ¬ Nat.Prime (factorialLighthouse N - k)) := by
  have hpos_dvd := PrimePulseGenerator.FactorialPrimorialGeneratorSource.factorialExec_pos_and_dvd N
  have hA_pos : 1 ≤ factorialLighthouse N := hpos_dvd.1
  have hk_dvd : k ∣ factorialLighthouse N := hpos_dvd.2 k (by linarith) hkN
  refine ⟨fun hp => ?_, fun h2k hp => ?_⟩
  · rcases hp.eq_one_or_self_of_dvd k (dvd_add hk_dvd (dvd_refl k)) with rfl | heq <;> linarith
  · have hk_le : k ≤ factorialLighthouse N := by linarith
    rcases hp.eq_one_or_self_of_dvd k (Nat.dvd_sub hk_dvd (dvd_refl k)) with rfl | heq
    · linarith
    · linarith [Nat.sub_add_cancel hk_le]

/-- **`P_n+1` Part II Version 8 (Two-Regime Factorial-Shift Phase Rotation vs. Phase Lock):** -/
theorem factorial_shift_rotates_below_and_locks_from_nextPrime {p q m : ℕ}
    (_hp : Nat.Prime p) (hq : Nat.Prime q)
    (h_next : PrimePulseGenerator.FactorialPrimorialGeneratorSource.IsNextPrimeAboveCutoff p q) :
    (p ≤ m → m < q → primorialLighthouse p ∣ factorialLighthouse m ∧ ¬ (q ∣ factorialLighthouse m)) ∧
    (q ≤ m → q * primorialLighthouse p ∣ factorialLighthouse m) ∧
    expandedZeroPhaseLighthouse 10 11 = factorialLighthouse 11 ∧
    expandedZeroPhaseLighthouse 7 11 ≠ factorialLighthouse 11 := by
  have hnot_dvd_fact : ∀ n : ℕ, n < q → ¬ (q ∣ factorialLighthouse n) := by
    intro n hlt
    induction n with
    | zero => exact hq.not_dvd_one
    | succ n ih =>
      unfold factorialLighthouse PrimePulseGenerator.FactorialPrimorialGeneratorSource.factorialExec
      intro hdvd
      rcases hq.dvd_mul.mp hdvd with hqn1 | hqfn
      · exact absurd (Nat.le_of_dvd (Nat.succ_pos n) hqn1) (not_le_of_gt hlt)
      · exact ih (Nat.lt_of_succ_lt hlt) hqfn
  have hfact_mono_dvd : ∀ a d : ℕ, factorialLighthouse a ∣ factorialLighthouse (a + d) := by
    intro a d
    induction d with
    | zero => simp
    | succ d ih =>
      rw [Nat.add_succ]
      show factorialLighthouse a ∣ (a + d + 1) * factorialLighthouse (a + d)
      exact dvd_mul_of_dvd_right ih _
  refine ⟨?_, ?_, rfl, ?_⟩
  · intro hpm hmq
    have hm_eq : p + (m - p) = m := Nat.add_sub_of_le hpm
    exact ⟨hm_eq ▸ dvd_trans (primorialLighthouse_dvd_factorialLighthouse p) (hfact_mono_dvd p (m - p)),
      hnot_dvd_fact m hmq⟩
  · intro hqm
    have hpm : p ≤ m := le_trans (le_of_lt h_next.2.1) hqm
    have hm_eq : p + (m - p) = m := Nat.add_sub_of_le hpm
    have hq_dvd : q ∣ factorialLighthouse m :=
      (PrimePulseGenerator.FactorialPrimorialGeneratorSource.factorialExec_pos_and_dvd m).2
        q (by linarith [hq.two_le]) hqm
    have hW_dvd : primorialLighthouse p ∣ factorialLighthouse m :=
      hm_eq ▸ dvd_trans (primorialLighthouse_dvd_factorialLighthouse p) (hfact_mono_dvd p (m - p))
    have hcop : Nat.Coprime q (primorialLighthouse p) :=
      hq.coprime_iff_not_dvd.mpr fun hdvd =>
        not_lt_of_ge
          ((PrimePulseGenerator.FactorialPrimorialGeneratorSource.prime_dvd_primorialUpTo_iff hq).mp hdvd)
          h_next.2.1
    exact hcop.mul_dvd_of_dvd_of_dvd hq_dvd hW_dvd
  · intro heq
    have h7 : expandedZeroPhaseLighthouse 7 11 = 55440 := rfl
    have h11 : factorialLighthouse 11 = 39916800 := rfl
    rw [h7, h11] at heq
    norm_num at heq

/-- **`P(n+1)` Version 8 Wave-to-Prefix Cycle Reconstruction Identity (`PrefixWaveAndSegmentGenerator` Thms 3A–3B):** -/
theorem wave_to_prefix_cycle_reconstruction_poly {N q : ℕ}
    (_hN : 2 ≤ N)
    (hq_next : PrimePulseGenerator.FactorialPrimorialGeneratorSource.IsNextPrimeAboveCutoff N q) :
    let A := factorialLighthouse N
    let W := primorialLighthouse N
    let gamma := A / W
    (∑ X ∈ Finset.range q,
      (Polynomial.X : Polynomial ℤ) ^ (X * A) *
        ∑ u ∈ (Finset.range A).filter (fun u => Nat.Coprime u W ∧ ¬ (q ∣ X * A + u)),
          (Polynomial.X : Polynomial ℤ) ^ u) =
    PrimePulseGenerator.PrimeWavePulseGeneratorSource.P_poly (q * W) *
      PrimePulseGenerator.PrimeWavePulseGeneratorSource.R_poly (q * W) gamma := by
  dsimp only
  set A := factorialLighthouse N
  set W := primorialLighthouse N
  set gamma := A / W
  have hq : Nat.Prime q := hq_next.1
  have hdvd_WA : W ∣ A := primorialLighthouse_dvd_factorialLighthouse N
  have hA_pos : 0 < A := (PrimePulseGenerator.FactorialPrimorialGeneratorSource.factorialExec_pos_and_dvd N).1
  have hW_pos : 0 < W := PrimePulseGenerator.FactorialPrimorialGeneratorSource.primorialUpTo_pos N
  have hA_eq : gamma * W = A := Nat.div_mul_cancel hdvd_WA
  have hqA_eq : gamma * (q * W) = q * A := by rw [← mul_assoc, mul_comm gamma q, mul_assoc, hA_eq]
  have hlhs :
      (∑ X ∈ Finset.range q,
        (Polynomial.X : Polynomial ℤ) ^ (X * A) *
          ∑ u ∈ (Finset.range A).filter (fun u => Nat.Coprime u W ∧ ¬ (q ∣ X * A + u)),
            (Polynomial.X : Polynomial ℤ) ^ u) =
      ∑ n ∈ (Finset.range (q * A)).filter (fun n => Nat.Coprime n (q * W)),
        (Polynomial.X : Polynomial ℤ) ^ n := by
    have hstep1 :
        (∑ X ∈ Finset.range q,
          (Polynomial.X : Polynomial ℤ) ^ (X * A) *
            ∑ u ∈ (Finset.range A).filter (fun u => Nat.Coprime u W ∧ ¬ (q ∣ X * A + u)),
              (Polynomial.X : Polynomial ℤ) ^ u) =
        ∑ p ∈ (Finset.range q).sigma
          (fun X => (Finset.range A).filter (fun u => Nat.Coprime u W ∧ ¬ (q ∣ X * A + u))),
          (Polynomial.X : Polynomial ℤ) ^ (p.1 * A + p.2) := by
      rw [Finset.sum_sigma]
      refine Finset.sum_congr rfl fun X _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => (pow_add _ _ _).symm
    rw [hstep1]
    apply Finset.sum_bij (fun p _ => p.1 * A + p.2)
    · rintro ⟨X, u⟩ hmem
      rw [Finset.mem_sigma] at hmem
      obtain ⟨hX_mem, hu_mem⟩ := hmem
      have hX_lt : X < q := Finset.mem_range.mp hX_mem
      obtain ⟨hu_lt_mem, hu_copW, hnot_q⟩ := Finset.mem_filter.mp hu_mem
      have hu_lt : u < A := Finset.mem_range.mp hu_lt_mem
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩
      · calc
          X * A + u < X * A + A := Nat.add_lt_add_left hu_lt _
          _ = (X + 1) * A := by ring
          _ ≤ q * A := Nat.mul_le_mul_right A (Nat.succ_le_of_lt hX_lt)
      · exact Nat.Coprime.mul_right ((hq.coprime_iff_not_dvd.mpr hnot_q).symm)
          ((coprime_of_dvd_shift (dvd_mul_of_dvd_right hdvd_WA X)).mpr hu_copW)
    · rintro ⟨X₁, u₁⟩ hm₁ ⟨X₂, u₂⟩ hm₂ heq
      rw [Finset.mem_sigma] at hm₁ hm₂
      have hu₁ : u₁ < A := Finset.mem_range.mp (Finset.mem_filter.mp hm₁.2).1
      have hu₂ : u₂ < A := Finset.mem_range.mp (Finset.mem_filter.mp hm₂.2).1
      have hdiv : X₁ = X₂ := by
        have hd₁ : (X₁ * A + u₁) / A = X₁ := by
          rw [Nat.add_comm (X₁ * A) u₁, Nat.add_mul_div_right u₁ X₁ hA_pos,
            Nat.div_eq_zero_iff.mpr (Or.inr hu₁), zero_add]
        have hd₂ : (X₂ * A + u₂) / A = X₂ := by
          rw [Nat.add_comm (X₂ * A) u₂, Nat.add_mul_div_right u₂ X₂ hA_pos,
            Nat.div_eq_zero_iff.mpr (Or.inr hu₂), zero_add]
        rw [← hd₁, ← hd₂, heq]
      subst hdiv
      exact Sigma.ext rfl (heq_of_eq (Nat.add_left_cancel heq))
    · intro n hn
      obtain ⟨hn_lt_mem, hn_cop⟩ := Finset.mem_filter.mp hn
      have hn_lt : n < q * A := Finset.mem_range.mp hn_lt_mem
      have hdm : (n / A) * A + n % A = n := by rw [mul_comm, Nat.div_add_mod]
      refine ⟨⟨n / A, n % A⟩, Finset.mem_sigma.mpr
        ⟨Finset.mem_range.mpr ((Nat.div_lt_iff_lt_mul hA_pos).mpr hn_lt),
         Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt n hA_pos), ?_, ?_⟩⟩, hdm⟩
      · exact (coprime_of_dvd_shift (dvd_mul_of_dvd_right hdvd_WA (n / A))).mp
          (hdm.symm ▸ hn_cop.coprime_mul_left_right)
      · rw [hdm]
        exact hq.coprime_iff_not_dvd.mp hn_cop.coprime_mul_right_right.symm
    · intros; rfl
  have hrhs :
      PrimePulseGenerator.PrimeWavePulseGeneratorSource.P_poly (q * W) *
        PrimePulseGenerator.PrimeWavePulseGeneratorSource.R_poly (q * W) gamma =
      ∑ n ∈ (Finset.range (q * A)).filter (fun n => Nat.Coprime n (q * W)),
        (Polynomial.X : Polynomial ℤ) ^ n := by
    unfold PrimePulseGenerator.PrimeWavePulseGeneratorSource.P_poly
      PrimePulseGenerator.PrimeWavePulseGeneratorSource.R_poly
      PrimePulseGenerator.PrimeWavePulseGeneratorSource.prefixSurvivors
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum, ← pow_add, ← Finset.sum_product']
    have hqW_pos : 0 < q * W := Nat.mul_pos hq.pos hW_pos
    symm
    apply Finset.sum_bij (fun n _ => (n % (q * W), n / (q * W)))
    · intro n hn
      obtain ⟨hn_lt_mem, hn_cop⟩ := Finset.mem_filter.mp hn
      have hn_lt : n < gamma * (q * W) := hqA_eq.symm ▸ Finset.mem_range.mp hn_lt_mem
      rw [Finset.mem_product, Topologies.ModularTopologies.unitResidueFinset,
        Finset.mem_filter, Finset.mem_range, Finset.mem_range]
      refine ⟨⟨Nat.mod_lt n hqW_pos, ?_⟩, (Nat.div_lt_iff_lt_mul hqW_pos).mpr hn_lt⟩
      rw [Nat.Coprime, ← Nat.gcd_rec (q * W) n, Nat.gcd_comm]
      exact hn_cop
    · intro n₁ _ n₂ _ heq
      have h1 : n₁ % (q * W) = n₂ % (q * W) := congrArg Prod.fst heq
      have h2 : n₁ / (q * W) = n₂ / (q * W) := congrArg Prod.snd heq
      rw [← Nat.div_add_mod n₁ (q * W), ← Nat.div_add_mod n₂ (q * W), h2, h1]
    · rintro ⟨v, c⟩ hvc
      rw [Finset.mem_product, Topologies.ModularTopologies.unitResidueFinset,
        Finset.mem_filter, Finset.mem_range, Finset.mem_range] at hvc
      obtain ⟨⟨hv_lt, hv_cop⟩, hc_lt⟩ := hvc
      refine ⟨v + c * (q * W), Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_,
        (PrefixCoset_Definition.coprime_add_mul_self v c (q * W)).mpr hv_cop⟩, ?_⟩
      · rw [← hqA_eq]
        calc
          v + c * (q * W) < q * W + c * (q * W) := Nat.add_lt_add_right hv_lt _
          _ = (c + 1) * (q * W) := by ring
          _ ≤ gamma * (q * W) := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hc_lt)
      · apply Prod.ext
        · rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hv_lt]
        · rw [Nat.add_mul_div_right v c hqW_pos,
            Nat.div_eq_zero_iff.mpr (Or.inr hv_lt), zero_add]
    · intros n _
      dsimp only
      rw [mul_comm (n / (q * W)) (q * W), add_comm, Nat.div_add_mod]
  rw [hlhs, hrhs]

/-- `F35`–`F36` (`IdeasConvoContinued.pdf` p. 2): On `gcd(b, 30) = 1` (`A = 120 = 5!, W = 30 = 5#`),
    squares collapse to the 2 CRT slots `{1, 49}` mod `120` and fourth powers collapse to slot `1` mod `120`. -/
theorem mod120_rough30_square_and_fourth_power_slots {b : ℕ} (hcop : Nat.Coprime b 30) :
    ((b ^ 2) % 120 = 1 ∨ (b ^ 2) % 120 = 49) ∧
    (b ^ 4) % 120 = 1 := by
  have hnot : ∀ p : ℕ, p ∣ 30 → 1 < p → ¬ (p ∣ b) := fun p hp30 hp1 hpb => by
    have hp_dvd1 : p ∣ 1 := hcop.gcd_eq_one ▸ Nat.dvd_gcd hpb hp30
    exact absurd (Nat.le_of_dvd zero_lt_one hp_dvd1) (not_le_of_gt hp1)
  have hmod8 : (b ^ 2) % 8 = 1 := by
    have hodd : b % 2 = 1 := by
      rcases Nat.mod_two_eq_zero_or_one b with h0 | h1
      · exact absurd (Nat.dvd_of_mod_eq_zero h0) (hnot 2 (by norm_num) (by norm_num))
      · exact h1
    have hb_eq : b = 2 * (b / 2) + 1 := by linarith [Nat.div_add_mod b 2]
    obtain ⟨m, hm⟩ : Even ((b / 2) * (b / 2 + 1)) := Nat.even_mul_succ_self (b / 2)
    have hsq_eq8 : b ^ 2 = 1 + m * 8 := by
      calc
        b ^ 2 = (2 * (b / 2) + 1) ^ 2 := by rw [← hb_eq]
        _ = 1 + 4 * ((b / 2) * (b / 2 + 1)) := by ring
        _ = 1 + m * 8 := by rw [hm]; ring
    rw [hsq_eq8, Nat.add_mul_mod_self_right]
  have hmod3 : (b ^ 2) % 3 = 1 := by
    have hlt3 : b % 3 < 3 := Nat.mod_lt b (by norm_num)
    have hne0 : b % 3 ≠ 0 := fun h0 => hnot 3 (by norm_num) (by norm_num) (Nat.dvd_of_mod_eq_zero h0)
    rw [Nat.pow_mod b 2 3]
    rcases hr : b % 3 with _ | _ | _ | k
    · exact absurd hr hne0
    · norm_num
    · norm_num
    · rw [hr] at hlt3; linarith
  have hmod24 : (b ^ 2) % 24 = 1 := by
    set x := (b ^ 2) % 24
    have hx_lt : x < 24 := Nat.mod_lt _ (by norm_num)
    have hx8 : x % 8 = 1 := by rw [Nat.mod_mod_of_dvd _ (by norm_num : 8 ∣ 24), hmod8]
    have hx3 : x % 3 = 1 := by rw [Nat.mod_mod_of_dvd _ (by norm_num : 3 ∣ 24), hmod3]
    have hx_eq : x = 8 * (x / 8) + 1 := by linarith [Nat.div_add_mod x 8]
    have hdiv3 : x / 8 < 3 := by linarith
    rcases hc : x / 8 with _ | _ | _ | k
    · rw [hc] at hx_eq; linarith
    · rw [hx_eq, hc] at hx3; norm_num at hx3
    · rw [hx_eq, hc] at hx3; norm_num at hx3
    · rw [hc] at hdiv3; linarith
  have hmod5 : (b ^ 2) % 5 = 1 ∨ (b ^ 2) % 5 = 4 := by
    have hlt5 : b % 5 < 5 := Nat.mod_lt b (by norm_num)
    have hne0 : b % 5 ≠ 0 := fun h0 => hnot 5 (by norm_num) (by norm_num) (Nat.dvd_of_mod_eq_zero h0)
    rw [Nat.pow_mod b 2 5]
    rcases hr : b % 5 with _ | _ | _ | _ | _ | k
    · exact absurd hr hne0
    · left; norm_num
    · right; norm_num
    · right; norm_num
    · left; norm_num
    · rw [hr] at hlt5; linarith
  have hsq120 : (b ^ 2) % 120 = 1 ∨ (b ^ 2) % 120 = 49 := by
    set y := (b ^ 2) % 120
    have hy_lt : y < 120 := Nat.mod_lt _ (by norm_num)
    have hy24 : y % 24 = 1 := by rw [Nat.mod_mod_of_dvd _ (by norm_num : 24 ∣ 120), hmod24]
    have hy5 : y % 5 = 1 ∨ y % 5 = 4 := by
      rw [Nat.mod_mod_of_dvd _ (by norm_num : 5 ∣ 120)]; exact hmod5
    have hy_eq : y = 24 * (y / 24) + 1 := by linarith [Nat.div_add_mod y 24]
    have hdiv5 : y / 24 < 5 := by linarith
    rcases hc : y / 24 with _ | _ | _ | _ | _ | k
    · left; rw [hc] at hy_eq; linarith
    · rw [hy_eq, hc] at hy5; norm_num at hy5
    · right; rw [hc] at hy_eq; linarith
    · rw [hy_eq, hc] at hy5; norm_num at hy5
    · rw [hy_eq, hc] at hy5; norm_num at hy5
    · rw [hc] at hdiv5; linarith
  refine ⟨hsq120, ?_⟩
  have hb4 : b ^ 4 = (b ^ 2) * (b ^ 2) := by ring
  rw [hb4, Nat.mul_mod]
  rcases hsq120 with h1 | h49
  · rw [h1]
  · rw [h49]

end

end ExactFlickerTheorem.FlickerWaveform.FactorialPrimorial_Anchor_Lighthouse
