module

public import Topologies.Domains.PvenDomains
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Int.GCD
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.Sqrt

set_option autoImplicit false
namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.FiberSpaceAnchorShearAndRamanujanAbelGemsBridge
open scoped BigOperators
@[expose] public section

/-!
# `28-M2d` — Anchor-Phase, Signed Shear-Wave, Reflected Square-Band, Ramanujan Hyperplane & Abel Gems Bridge
Pure discrete `ℕ / ℤ / ℚ` bridge (`LAW-4` & `LAW-5` clean; Pillar 20): common-anchor/factorial phase & vertical-shield depth,
signed QR shear-wave Bézout phase, cofactor divisibility, moving reflected square-band horizon `h = min b (Nat.sqrt (2 * M - p ^ a * c))`,
native catalog closure `Q + J - U - L = G(2M)`, integer Ramanujan hyperplane Parseval `∑ f_hat^2 = q^2 ∑ f^2 - q M^2` & tail parabola
`q * r_tail * (q - r_tail)`, `W_30` tower, homomorphic dot product, pure `ℤ`/`ℚ` Abel bounds, and QSE level equidistribution.
-/
-- SECTION 1: COMMON ANCHOR PHASE, FACTORIAL BRACKET/RESET, SIGNED QR SHEAR WAVE & COFACTOR DIVISIBILITY

/-- Common modular anchor through `n`, factorial reset, `k!`-bracket multiples/gap, iterated quotient, and vertical-shield depth. -/
def CommonAnchor (A n : ℕ) : Prop := ∀ d : ℕ, 0 < d → d ≤ n → d ∣ A
def FactorialReset (A n : ℕ) : Prop := 0 < A ∧ n.factorial ∣ A
def factorialLowerMultiple (N k : ℕ) : ℕ := (N / k.factorial) * k.factorial
def factorialUpperMultiple (N k : ℕ) : ℕ := (N / k.factorial + 1) * k.factorial
def factorialReverseGap (N k : ℕ) : ℕ := factorialUpperMultiple N k - N
def quotientIter (N b : ℕ) : ℕ → ℕ | 0 => N | e + 1 => quotientIter N b e / b
def VerticalShieldDepth (N b e : ℕ) : Prop := 0 < N ∧ 2 ≤ b ∧ b ^ e ∣ N ∧ ¬ b ^ (e + 1) ∣ N
/-- Common-anchor factorial specialization, multiple closure, reset transfer, and arbitrary phase transport. -/
theorem commonAnchor_factorial_and_phase_transport (n : ℕ) :
    CommonAnchor n.factorial n ∧ (∀ {A c : ℕ}, CommonAnchor A n → CommonAnchor (c * A) n) ∧
    (∀ {A : ℕ}, FactorialReset A n → CommonAnchor A n) ∧
    (∀ {A N B d t : ℕ}, CommonAnchor A n → CommonAnchor B n → 0 < d → d ≤ n →
      (A + t) % d = t % d ∧ N % d = (N % B) % d ∧ (N + t) % d = (N % B + t) % d) ∧
    (∀ {X Y B d t : ℕ}, CommonAnchor B n → X % B = Y % B → 0 < d → d ≤ n → X % d = Y % d ∧ (X + t) % d = (Y + t) % d) := by
  have htr : ∀ {A N B d t : ℕ}, CommonAnchor A n → CommonAnchor B n → 0 < d → d ≤ n →
      (A + t) % d = t % d ∧ N % d = (N % B) % d ∧ (N + t) % d = (N % B + t) % d := fun {A N B d t} hA hB hd hdn => by
    have hz := Nat.mod_eq_zero_of_dvd (hA d hd hdn); have hred := (Nat.mod_mod_of_dvd N (hB d hd hdn)).symm
    exact ⟨(Nat.mod_add_mod A d t).symm.trans (by simp [hz]), hred, ((Nat.mod_add_mod N d t).symm.trans (by rw [hred])).trans (Nat.mod_add_mod (N % B) d t)⟩
  refine ⟨fun _ hd hdn => Nat.dvd_factorial hd hdn, fun hA d hd hdn => dvd_mul_of_dvd_right (hA d hd hdn) _,
    fun ⟨_, hf⟩ d hd hdn => dvd_trans (Nat.dvd_factorial hd hdn) hf, htr, fun {X Y B d t} hB hXY hd hdn => ?_⟩
  have hX := htr (N := X) (t := t) hB hB hd hdn; have hY := htr (N := Y) (t := t) hB hB hd hdn
  exact ⟨by rw [hX.2.1, hXY, ← hY.2.1], by rw [hX.2.2, hXY, ← hY.2.2]⟩
/-- Factorial bracket reconstruction, two-sided gap identity, phase shift, and vertical-shield core stripping. -/
theorem factorial_bracket_and_vertical_shield (N k : ℕ) :
    factorialLowerMultiple N k + N % k.factorial = N ∧ (factorialLowerMultiple N k ≤ N ∧ N < factorialUpperMultiple N k) ∧
    N % k.factorial < k.factorial ∧ N % k.factorial + factorialReverseGap N k = k.factorial ∧
    (∀ d t : ℕ, 0 < d → d ≤ k → (N + t) % d = (N % k.factorial + t) % d) ∧
    (∀ b e : ℕ, quotientIter N b e = N / b ^ e) ∧
    (∀ b e : ℕ, VerticalShieldDepth N b e → b ^ e * quotientIter N b e = N ∧ ¬ b ∣ quotientIter N b e) := by
  have hrec : factorialLowerMultiple N k + N % k.factorial = N := by unfold factorialLowerMultiple; rw [Nat.mul_comm]; exact Nat.div_add_mod N k.factorial
  have hmod : N % k.factorial < k.factorial := Nat.mod_lt N (Nat.factorial_pos k)
  have hu : factorialUpperMultiple N k = factorialLowerMultiple N k + k.factorial := by unfold factorialUpperMultiple factorialLowerMultiple; ring
  have hlt : N < factorialUpperMultiple N k := by linarith [hrec, hmod, hu]
  have hgap : N % k.factorial + factorialReverseGap N k = k.factorial := Nat.add_left_cancel
    (show factorialLowerMultiple N k + (N % k.factorial + factorialReverseGap N k) = factorialLowerMultiple N k + k.factorial by
      unfold factorialReverseGap; rw [← add_assoc, hrec, Nat.add_sub_of_le (le_of_lt hlt), hu])
  have hqiter : ∀ b e : ℕ, quotientIter N b e = N / b ^ e := fun b e => by
    induction e with | zero => simp [quotientIter] | succ e ih => rw [quotientIter, ih, Nat.div_div_eq_div_mul, pow_succ]
  obtain ⟨hca, _, _, htr, _⟩ := commonAnchor_factorial_and_phase_transport k
  refine ⟨hrec, ⟨Nat.div_mul_le_self N k.factorial, hlt⟩, hmod, hgap, fun d t hd hdk => (htr (N := N) (t := t) hca hca hd hdk).2.2,
    hqiter, fun b e ⟨_, _, hdvd, hndvd⟩ => by rw [hqiter b e]; have hmul := Nat.mul_div_cancel' hdvd; exact ⟨hmul, fun ⟨m, hm⟩ => hndvd ⟨m, by rw [← hmul, hm, pow_succ]; ring⟩⟩⟩
/-- Signed QR codec `(X / q, X % q)`, canonical residual `0 ≤ c.2 < q`, natural lift, shear wave, and Bézout inverse phase. -/
def signedQREncode (X q : ℤ) : ℤ × ℤ := (X / q, X % q)
def signedQRDecode (q : ℤ) (c : ℤ × ℤ) : ℤ := q * c.1 + c.2
def SignedQRCanonical (q : ℤ) (c : ℤ × ℤ) : Prop := 0 ≤ c.2 ∧ c.2 < q
def liftNatQR (c : ℕ × ℕ) : ℤ × ℤ := ((c.1 : ℤ), (c.2 : ℤ))
def shearWaveVal (j Gamma W a t : ℤ) : ℤ := j * (Gamma * W) + a + t * W
def shearWaveCoord (q j Gamma W a t : ℤ) : ℤ × ℤ := signedQREncode (shearWaveVal j Gamma W a t) q
def coprimeInversePhase (q W : ℕ) (j Gamma a rho : ℤ) : ℤ := (Nat.gcdA W q * (rho - shearWaveVal j Gamma (W : ℤ) a 0)) % (q : ℤ)
def coprimeInverseQuot (q W : ℕ) (j Gamma a rho : ℤ) : ℤ :=
  -(Nat.gcdB W q) * (rho - shearWaveVal j Gamma (W : ℤ) a 0) - (W : ℤ) * ((Nat.gcdA W q * (rho - shearWaveVal j Gamma (W : ℤ) a 0)) / (q : ℤ))
/-- Canonical signed QR representation is unique at every positive modulus `q > 0`. -/
theorem signedQR_canonical_unique {q : ℤ} (hq : 0 < q) {c d : ℤ × ℤ}
    (hc : SignedQRCanonical q c) (hd : SignedQRCanonical q d) (h : signedQRDecode q c = signedQRDecode q d) : c = d := by
  unfold SignedQRCanonical at hc hd; unfold signedQRDecode at h
  have hQ : c.1 = d.1 := by
    apply le_antisymm
    · by_contra hn; have hm := mul_le_mul_of_nonneg_left (Int.lt_iff_add_one_le.mp (lt_of_not_ge hn)) (le_of_lt hq)
      have hx : q * (d.1 + 1) = q * d.1 + q := (by ring); linarith [hc.1, hd.2, hm, hx]
    · by_contra hn; have hm := mul_le_mul_of_nonneg_left (Int.lt_iff_add_one_le.mp (lt_of_not_ge hn)) (le_of_lt hq)
      have hx : q * (c.1 + 1) = q * c.1 + q := (by ring); linarith [hd.1, hc.2, hm, hx]
  exact Prod.ext hQ (by rw [hQ] at h; linarith)
private theorem bezout_wave_reconstruct {q W u v : ℤ} (hbez : W * u + q * v = 1) (B0 rho : ℤ) :
    B0 + W * ((u * (rho - B0)) % q) = q * (-v * (rho - B0) - W * ((u * (rho - B0)) / q)) + rho := by
  have hz : q * ((u * (rho - B0)) / q) + (u * (rho - B0)) % q - u * (rho - B0) = 0 := sub_eq_zero.mpr (Int.mul_ediv_add_emod _ _)
  calc B0 + W * ((u * (rho - B0)) % q) = q * (-v * (rho - B0) - W * ((u * (rho - B0)) / q)) + rho + (W * u + q * v - 1) * (rho - B0) + W * (q * ((u * (rho - B0)) / q) + (u * (rho - B0)) % q - u * (rho - B0)) := by ring
    _ = q * (-v * (rho - B0) - W * ((u * (rho - B0)) / q)) + rho := by rw [hbez, hz]; ring
/-- Natural-to-signed QR encode lift, shear-wave ray shift, segment transport, and coprime Bézout phase uniqueness. -/
theorem shearBridge_natural_encode_and_coprime_phase :
    (∀ {q : ℕ}, 0 < q → ∀ N : ℕ, signedQREncode (N : ℤ) (q : ℤ) = liftNatQR (N / q, N % q)) ∧
    (∀ {q : ℤ}, 0 < q → ∀ j Gamma W a t k : ℤ,
      shearWaveCoord q j Gamma W a (t + k * q) = ((shearWaveCoord q j Gamma W a t).1 + k * W, (shearWaveCoord q j Gamma W a t).2)) ∧
    (∀ q j Gamma W a t h : ℤ, shearWaveCoord q (j + h) Gamma W a (t - h * Gamma) = shearWaveCoord q j Gamma W a t) ∧
    (∀ {q W : ℕ}, 0 < q → Nat.Coprime W q → ∀ j Gamma a t rho : ℤ, 0 ≤ rho ∧ rho < (q : ℤ) →
      ((shearWaveCoord (q : ℤ) j Gamma (W : ℤ) a t).2 = rho ↔ t % (q : ℤ) = coprimeInversePhase q W j Gamma a rho) ∧
      (∃! s : ℤ, (0 ≤ s ∧ s < (q : ℤ)) ∧ (shearWaveCoord (q : ℤ) j Gamma (W : ℤ) a s).2 = rho)) := by
  have henc_can : ∀ {q : ℤ}, 0 < q → ∀ X : ℤ, SignedQRCanonical q (signedQREncode X q) := fun hq X => ⟨Int.emod_nonneg X (ne_of_gt hq), Int.emod_lt_of_pos X hq⟩
  have hdec_enc : ∀ X q : ℤ, signedQRDecode q (signedQREncode X q) = X := Int.mul_ediv_add_emod
  have hray : ∀ {q : ℤ}, 0 < q → ∀ j Gamma W a t k : ℤ,
      shearWaveCoord q j Gamma W a (t + k * q) = ((shearWaveCoord q j Gamma W a t).1 + k * W, (shearWaveCoord q j Gamma W a t).2) := fun {q} hq j Gamma W a t k => by
    unfold shearWaveCoord; have hcan2 := henc_can hq (shearWaveVal j Gamma W a t)
    refine signedQR_canonical_unique hq (henc_can hq _) hcan2 ?_
    rw [hdec_enc]; have hX := hdec_enc (shearWaveVal j Gamma W a t) q; unfold signedQRDecode at hX ⊢
    conv_lhs => rw [(show shearWaveVal j Gamma W a (t + k * q) = shearWaveVal j Gamma W a t + q * (k * W) by unfold shearWaveVal; ring), ← hX]
    dsimp only; ring
  refine ⟨fun {q} hq N => ?_, hray, fun q j Gamma W a t h => by
    unfold shearWaveCoord; rw [(show shearWaveVal (j + h) Gamma W a (t - h * Gamma) = shearWaveVal j Gamma W a t by unfold shearWaveVal; ring)],
    fun {q W} hq hcop j Gamma a t rho hr => ?_⟩
  · have hqZ : (0 : ℤ) < (q : ℤ) := Int.ofNat_lt.mpr hq
    apply signedQR_canonical_unique hqZ (henc_can hqZ _) ⟨Int.natCast_nonneg (N % q), Int.ofNat_lt.mpr (Nat.mod_lt N hq)⟩
    rw [hdec_enc]; unfold signedQRDecode liftNatQR; dsimp only; exact_mod_cast (Nat.div_add_mod N q).symm
  · have hqZ : (0 : ℤ) < (q : ℤ) := Int.ofNat_lt.mpr hq
    have hbez : (W : ℤ) * Nat.gcdA W q + (q : ℤ) * Nat.gcdB W q = 1 := by
      have hg : Nat.gcd W q = 1 := hcop; exact (Nat.gcd_eq_gcd_ab W q).symm.trans (by rw [hg]; rfl)
    have hval : ∀ s : ℤ, shearWaveVal j Gamma (W : ℤ) a s = shearWaveVal j Gamma (W : ℤ) a 0 + (W : ℤ) * s := fun _ => by unfold shearWaveVal; ring
    have hinv_coord : shearWaveCoord (q : ℤ) j Gamma (W : ℤ) a (coprimeInversePhase q W j Gamma a rho) = (coprimeInverseQuot q W j Gamma a rho, rho) := by
      unfold shearWaveCoord; apply signedQR_canonical_unique hqZ (henc_can hqZ _) ⟨hr.1, hr.2⟩
      rw [hdec_enc, hval]; unfold signedQRDecode coprimeInversePhase coprimeInverseQuot; dsimp only
      exact bezout_wave_reconstruct hbez (shearWaveVal j Gamma (W : ℤ) a 0) rho
    have hiff : ∀ s : ℤ, (shearWaveCoord (q : ℤ) j Gamma (W : ℤ) a s).2 = rho ↔ s % (q : ℤ) = coprimeInversePhase q W j Gamma a rho := fun s =>
      ⟨fun hs => by
        have hx := (hdec_enc (shearWaveVal j Gamma (W : ℤ) a s) (q : ℤ)).symm
        change shearWaveVal j Gamma (W : ℤ) a s = (q : ℤ) * (shearWaveCoord (q : ℤ) j Gamma (W : ℤ) a s).1 + (shearWaveCoord (q : ℤ) j Gamma (W : ℤ) a s).2 at hx
        rw [hs, hval s] at hx; set Qs := (shearWaveCoord (q : ℤ) j Gamma (W : ℤ) a s).1
        have hd : rho - shearWaveVal j Gamma (W : ℤ) a 0 = (W : ℤ) * s - (q : ℤ) * Qs := by linarith
        have hu : Nat.gcdA W q * (rho - shearWaveVal j Gamma (W : ℤ) a 0) = s + (q : ℤ) * (-Nat.gcdA W q * Qs - Nat.gcdB W q * s) := by
          rw [hd]
          calc Nat.gcdA W q * ((W : ℤ) * s - (q : ℤ) * Qs) = s * ((W : ℤ) * Nat.gcdA W q + (q : ℤ) * Nat.gcdB W q) + (q : ℤ) * (-Nat.gcdA W q * Qs - Nat.gcdB W q * s) := by ring
            _ = s + (q : ℤ) * (-Nat.gcdA W q * Qs - Nat.gcdB W q * s) := by rw [hbez]; ring
        unfold coprimeInversePhase; rw [hu, Int.add_mul_emod_self_left],
      fun hs => by
        have he := Int.mul_ediv_add_emod s (q : ℤ); rw [hs] at he
        rw [(show s = coprimeInversePhase q W j Gamma a rho + (s / (q : ℤ)) * (q : ℤ) from he.symm.trans (by ring)), hray hqZ]
        exact congrArg Prod.snd hinv_coord⟩
    refine ⟨hiff t, coprimeInversePhase q W j Gamma a rho, ⟨⟨Int.emod_nonneg _ (ne_of_gt hqZ), Int.emod_lt_of_pos _ hqZ⟩, congrArg Prod.snd hinv_coord⟩,
      fun s ⟨hsb, hsr⟩ => by have he := (hiff s).mp hsr; rwa [Int.emod_eq_of_lt hsb.1 hsb.2] at he⟩
/-- Lower-endpoint, complement-endpoint, and double-endpoint `q`-divisible cofactor slices inside `F`. -/
def sameEndpointCofactors (F : Finset ℕ) (p q : ℕ) : Finset ℕ := F.filter (fun z => q ∣ p * z)
def crossEndpointCofactors (F : Finset ℕ) (M p q : ℕ) : Finset ℕ := F.filter (fun z => q ∣ 2 * M - p * z)
def doubleEndpointCofactors (F : Finset ℕ) (M p q : ℕ) : Finset ℕ := F.filter (fun z => q ∣ p * z ∧ q ∣ 2 * M - p * z)
/-- Complementary cofactor divisibility laws (prime cofactor descent, target residue lock, double-end division, self-exclusion). -/
theorem complementary_cofactor_divisibility_laws (M p q : ℕ) (F : Finset ℕ) (hphys : ∀ z ∈ F, p * z ≤ 2 * M) :
    (∀ z : ℕ, q.Prime → ¬ q ∣ p → z ∈ sameEndpointCofactors F p q → q ∣ z) ∧ (∀ z : ℕ, z ∈ F → q ∣ z → z ∈ sameEndpointCofactors F p q) ∧
    (∀ z : ℕ, z ∈ crossEndpointCofactors F M p q → (2 * M) % q = (p * z) % q) ∧ (∀ z : ℕ, z ∈ doubleEndpointCofactors F M p q → q ∣ 2 * M) ∧
    (¬ p ∣ 2 * M → ∀ z ∈ F, ¬ p ∣ 2 * M - p * z) ∧
    (doubleEndpointCofactors F M p q ⊆ sameEndpointCofactors F p q ∧ doubleEndpointCofactors F M p q ⊆ crossEndpointCofactors F M p q) := by
  refine ⟨fun z hq hqnp hz => (hq.dvd_mul.mp (Finset.mem_filter.mp hz).2).resolve_left hqnp,
    fun z hzF hqz => Finset.mem_filter.mpr ⟨hzF, dvd_mul_of_dvd_right hqz p⟩, fun z hz => ?_,
    fun z hz => by obtain ⟨hzF, hx, hy⟩ := Finset.mem_filter.mp hz; simpa only [Nat.add_sub_of_le (hphys z hzF)] using dvd_add hx hy,
    fun hnp z hzF hpc => hnp (by simpa only [Nat.add_sub_of_le (hphys z hzF)] using dvd_add (dvd_mul_right p z) hpc),
    ⟨fun z hz => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hz).1, (Finset.mem_filter.mp hz).2.1⟩,
     fun z hz => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hz).1, (Finset.mem_filter.mp hz).2.2⟩⟩⟩
  obtain ⟨hzF, hy⟩ := Finset.mem_filter.mp hz
  calc (2 * M) % q = (p * z + (2 * M - p * z)) % q := by rw [Nat.add_sub_of_le (hphys z hzF)]
    _ = ((p * z) % q + (2 * M - p * z) % q) % q := Nat.add_mod _ _ _
    _ = (p * z) % q := by simp [Nat.mod_eq_zero_of_dvd hy]

-- SECTION 2: MOVING REFLECTED SQUARE-BAND HORIZON & NATIVE CATALOG CLOSURE (`Q + J - U - L = G(2M)`)
/-- Clipped square-onset active horizon `min b (Nat.sqrt n)`, moving reflected horizon, strike predicate, and head clip. -/
def activeHorizon (b n : ℕ) : ℕ := min b (Nat.sqrt n)
def reflectedHorizon (M p a b c : ℕ) : ℕ := activeHorizon b (2 * M - p ^ a * c)
def ProperPrimeStrike (q n : ℕ) : Prop := q ^ 2 ≤ n ∧ q ∣ n
def headClip (P : Finset ℕ) (M d h : ℕ) : Finset ℕ := P.filter (fun c => d * c + h ^ 2 ≤ 2 * M)
/-- Exact characterization of the clipped square-onset active horizon `min b (Nat.sqrt n)`. -/
theorem active_horizon_char_and_catalog (b n : ℕ) :
    activeHorizon b n ≤ b ∧ (∀ q : ℕ, (q.Prime ∧ q ≤ activeHorizon b n) ↔ (q.Prime ∧ q ≤ b ∧ q ^ 2 ≤ n)) ∧
    (∀ h : ℕ, h ≤ b → (activeHorizon b n = h ↔ h ^ 2 ≤ n ∧ (h = b ∨ n < (h + 1) ^ 2))) := by
  refine ⟨Nat.min_le_left b (Nat.sqrt n),
    fun q => ⟨fun ⟨hq, hle⟩ => ⟨hq, (le_min_iff.mp hle).1, (Nat.le_sqrt').mp (le_min_iff.mp hle).2⟩,
      fun ⟨hq, hb, hsq⟩ => ⟨hq, le_min hb ((Nat.le_sqrt').mpr hsq)⟩⟩, fun h hh => ⟨fun hEq => ?_, fun ⟨hSq, hcase⟩ => ?_⟩⟩
  · have hLow : h ≤ Nat.sqrt n := by rw [← hEq]; exact Nat.min_le_right b (Nat.sqrt n)
    refine ⟨(Nat.le_sqrt').mp hLow, ?_⟩; by_cases hLast : h = b
    · exact Or.inl hLast
    · right; apply lt_of_not_ge; intro hSq
      have hmin : h + 1 ≤ min b (Nat.sqrt n) := le_min (Nat.succ_le_of_lt (lt_of_le_of_ne hh hLast)) ((Nat.le_sqrt').mpr hSq)
      have hEq' : min b (Nat.sqrt n) = h := hEq; rw [hEq'] at hmin; exact Nat.not_succ_le_self h hmin
  · rcases hcase with rfl | hUpper
    · exact Nat.min_eq_left ((Nat.le_sqrt').mpr hSq)
    · have hHigh : Nat.sqrt n < h + 1 := lt_of_not_ge fun hle => not_le_of_gt hUpper ((Nat.le_sqrt').mp hle)
      unfold activeHorizon; rw [le_antisymm (Nat.le_of_lt_succ hHigh) ((Nat.le_sqrt').mpr hSq)]; exact Nat.min_eq_right hh
/-- Moving reflected horizon phase-avoidance equivalence, disjoint square-band partition, and head-clip difference. -/
theorem reflected_horizon_phase_avoid_and_band_partition (M p a b : ℕ) (P : Finset ℕ) :
    (∀ c : ℕ, p ^ a * c ≤ 2 * M → ((∀ q : ℕ, q.Prime → q ≤ reflectedHorizon M p a b c → (p ^ a * c) % q ≠ (2 * M) % q) ↔
      (∀ q : ℕ, q.Prime → q ≤ b → ¬ ProperPrimeStrike q (2 * M - p ^ a * c)))) ∧
    P = (Finset.range (b + 1)).biUnion (fun h => P.filter (fun c => reflectedHorizon M p a b c = h)) ∧
    P.card = ∑ h ∈ Finset.range (b + 1), (P.filter (fun c => reflectedHorizon M p a b c = h)).card ∧
    (∀ h : ℕ, headClip P M (p ^ a) (h + 1) ⊆ headClip P M (p ^ a) h ∧
      (headClip P M (p ^ a) h \ headClip P M (p ^ a) (h + 1)).card + (headClip P M (p ^ a) (h + 1)).card = (headClip P M (p ^ a) h).card) := by
  have hunion : P = (Finset.range (b + 1)).biUnion (fun h => P.filter (fun c => reflectedHorizon M p a b c = h)) := by
    ext c; simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
    exact ⟨fun hc => ⟨reflectedHorizon M p a b c, Nat.lt_succ_of_le (Nat.min_le_left _ _), hc, rfl⟩, fun ⟨_, _, hc, _⟩ => hc⟩
  have hcard : P.card = ∑ h ∈ Finset.range (b + 1), (P.filter (fun c => reflectedHorizon M p a b c = h)).card := by
    conv_lhs => rw [hunion]
    exact Finset.card_biUnion fun h _ k _ hne => Finset.disjoint_left.mpr fun c hc hk => hne ((Finset.mem_filter.mp hc).2.symm.trans (Finset.mem_filter.mp hk).2)
  refine ⟨fun c hphys => ?_, hunion, hcard, fun h => ?_⟩
  · have hDiv (q : ℕ) : q ∣ 2 * M - p ^ a * c ↔ (p ^ a * c) % q = (2 * M) % q := (Nat.modEq_iff_dvd' hphys).symm
    have hcat := (active_horizon_char_and_catalog b (2 * M - p ^ a * c)).2.1
    exact ⟨fun hAv q hq hqb hStr => hAv q hq ((hcat q).mpr ⟨hq, hqb, hStr.1⟩).2 ((hDiv q).mp hStr.2),
      fun hAv q hq hqh hMod => by obtain ⟨_, hqb, hsq⟩ := (hcat q).mp ⟨hq, hqh⟩; exact hAv q hq hqb ⟨hsq, (hDiv q).mpr hMod⟩⟩
  · have hsub : headClip P M (p ^ a) (h + 1) ⊆ headClip P M (p ^ a) h := fun c hc => by
      obtain ⟨hcP, hle⟩ := Finset.mem_filter.mp hc
      exact Finset.mem_filter.mpr ⟨hcP, (Nat.add_le_add_left (by simpa only [pow_two] using Nat.mul_le_mul (Nat.le_succ h) (Nat.le_succ h)) _).trans hle⟩
    exact ⟨hsub, Finset.card_sdiff_add_card_eq_card hsub⟩
/-- Bilateral native envelope holding shell/credit floors and upper/lower shield caps, plus margin, merge, and fold. -/
structure BilateralEnvelope where
  qFloor : ℕ
  creditFloor : ℕ
  upperCap : ℕ
  lowerCap : ℕ
def envelopeMargin (e : BilateralEnvelope) : ℤ := (e.qFloor : ℤ) + (e.creditFloor : ℤ) - (e.upperCap : ℤ) - (e.lowerCap : ℤ)
def envelopeMerge (e f : BilateralEnvelope) : BilateralEnvelope := ⟨max e.qFloor f.qFloor, max e.creditFloor f.creditFloor, min e.upperCap f.upperCap, min e.lowerCap f.lowerCap⟩
def envelopeFold (seed : BilateralEnvelope) : List BilateralEnvelope → BilateralEnvelope | [] => seed | e :: es => envelopeMerge e (envelopeFold seed es)
/-- Exact native catalog closure `Q + J - U - L = G(2M)`, witness floor, and envelope-fold monotonicity. -/
theorem native_catalog_closure_and_envelope_fold {α : Type*} [DecidableEq α]
    (QSet USet LSet : Finset α) (hU : USet ⊆ QSet) (hL : LSet ⊆ QSet) :
    let GSet := QSet \ (USet ∪ LSet); let JSet := USet ∩ LSet
    (GSet.card + (USet ∪ LSet).card = QSet.card ∧ (USet ∪ LSet).card + JSet.card = USet.card + LSet.card ∧
      (QSet.card : ℤ) + (JSet.card : ℤ) - (USet.card : ℤ) - (LSet.card : ℤ) = (GSet.card : ℤ)) ∧
    (∀ e : BilateralEnvelope, e.qFloor ≤ QSet.card → e.creditFloor ≤ JSet.card → USet.card ≤ e.upperCap → LSet.card ≤ e.lowerCap →
      e.qFloor + e.creditFloor - (e.upperCap + e.lowerCap) ≤ GSet.card ∧ envelopeMargin e ≤ (GSet.card : ℤ) ∧ (0 < envelopeMargin e → GSet.Nonempty)) ∧
    (∀ (seed : BilateralEnvelope) (es : List BilateralEnvelope), envelopeMargin seed ≤ envelopeMargin (envelopeFold seed es) ∧
      (∀ e ∈ es, envelopeMargin e ≤ envelopeMargin (envelopeFold seed es))) := by
  have h1 := Finset.card_sdiff_add_card_eq_card (Finset.union_subset hU hL); have h2 := Finset.card_union_add_card_inter USet LSet
  have h1Z : ((QSet \ (USet ∪ LSet)).card : ℤ) + ((USet ∪ LSet).card : ℤ) = (QSet.card : ℤ) := by exact_mod_cast h1
  have h2Z : ((USet ∪ LSet).card : ℤ) + ((USet ∩ LSet).card : ℤ) = (USet.card : ℤ) + (LSet.card : ℤ) := by exact_mod_cast h2
  have hZ : (QSet.card : ℤ) + ((USet ∩ LSet).card : ℤ) - (USet.card : ℤ) - (LSet.card : ℤ) = ((QSet \ (USet ∪ LSet)).card : ℤ) := by linarith
  have hml : ∀ e f : BilateralEnvelope, envelopeMargin e ≤ envelopeMargin (envelopeMerge e f) := fun e f => by
    unfold envelopeMargin envelopeMerge
    linarith [Int.ofNat_le.mpr (le_max_left e.qFloor f.qFloor), Int.ofNat_le.mpr (le_max_left e.creditFloor f.creditFloor),
      Int.ofNat_le.mpr (min_le_left e.upperCap f.upperCap), Int.ofNat_le.mpr (min_le_left e.lowerCap f.lowerCap)]
  have hmr : ∀ e f : BilateralEnvelope, envelopeMargin f ≤ envelopeMargin (envelopeMerge e f) := fun e f => by simpa only [envelopeMerge, max_comm, min_comm] using hml f e
  refine ⟨⟨h1, h2, hZ⟩, fun e hq hj hu hl => ?_, fun seed es => ?_⟩
  · have hle : envelopeMargin e ≤ ((QSet \ (USet ∪ LSet)).card : ℤ) := by
      unfold envelopeMargin; linarith [Int.ofNat_le.mpr hq, Int.ofNat_le.mpr hj, Int.ofNat_le.mpr hu, Int.ofNat_le.mpr hl]
    exact ⟨Nat.sub_le_iff_le_add.mpr (by linarith [h1, h2, hq, hj, hu, hl]), hle, fun hpos => Finset.card_pos.mp (Int.ofNat_lt.mp (lt_of_lt_of_le hpos hle))⟩
  · induction es with
    | nil => exact ⟨le_rfl, fun _ h => by simp at h⟩
    | cons e es ih =>
      refine ⟨ih.1.trans (hmr e (envelopeFold seed es)), fun f hf => ?_⟩
      rcases List.mem_cons.mp hf with rfl | htail
      · exact hml f (envelopeFold seed es)
      · exact (ih.2 f htail).trans (hmr e (envelopeFold seed es))

-- SECTION 3: EXACT INTEGER RAMANUJAN HYPERPLANE PROJECTION, PARSEVAL CONSERVATION & WINDOW TAIL PARABOLA
/-- Integer-scaled Ramanujan hyperplane projection `f_hat(r0) = q * f(r0) - ∑ r ∈ range q, f(r)` and lane QR codec. -/
def ramanujanHyperplaneProj (q : ℕ) (f : ℕ → ℤ) (r0 : ℕ) : ℤ := (q : ℤ) * f r0 - ∑ r ∈ Finset.range q, f r
structure EncodedLaneWeight where
  laneAnchor : ℤ
  resQuot : ℤ
  resRem : ℤ
def encodeLaneWeight (w laneAnchor d : ℤ) : EncodedLaneWeight := ⟨laneAnchor, (w - laneAnchor) / d, (w - laneAnchor) % d⟩
def decodeLaneWeight (cell : EncodedLaneWeight) (d : ℤ) : ℤ := cell.laneAnchor + d * cell.resQuot + cell.resRem
/-- Zero-sum orthogonality, exact integer Parseval conservation `∑ f_hat^2 = q^2 ∑ f^2 - q M^2`, and lossless QR inversion. -/
theorem ramanujan_hyperplane_parseval_and_qr_inversion (q : ℕ) (f : ℕ → ℤ) :
    (∑ r0 ∈ Finset.range q, ramanujanHyperplaneProj q f r0 = 0) ∧
    (∑ r0 ∈ Finset.range q, (ramanujanHyperplaneProj q f r0) ^ 2 = (q : ℤ) ^ 2 * (∑ r0 ∈ Finset.range q, (f r0) ^ 2) - (q : ℤ) * (∑ r ∈ Finset.range q, f r) ^ 2) ∧
    (0 < q → ∀ r0 : ℕ, let M := ∑ r ∈ Finset.range q, f r
      ramanujanHyperplaneProj q f r0 + M % (q : ℤ) = (q : ℤ) * (f r0 - M / (q : ℤ)) ∧
      M / (q : ℤ) + (ramanujanHyperplaneProj q f r0 + M % (q : ℤ)) / (q : ℤ) = f r0 ∧ (ramanujanHyperplaneProj q f r0 + M % (q : ℤ)) % (q : ℤ) = 0) := by
  set M0 := ∑ r ∈ Finset.range q, f r
  refine ⟨(by unfold ramanujanHyperplaneProj; rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring), ?_, fun hq r0 => ?_⟩
  · have hexp : ∀ r0, (ramanujanHyperplaneProj q f r0) ^ 2 = ((q : ℤ) ^ 2 * (f r0) ^ 2 - (2 * (q : ℤ) * M0) * f r0) + M0 ^ 2 := fun r0 => by
      unfold ramanujanHyperplaneProj; change ((q : ℤ) * f r0 - M0) ^ 2 = _; ring
    simp_rw [hexp]; rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    change ((q : ℤ) ^ 2 * ∑ x ∈ Finset.range q, (f x) ^ 2 - 2 * (q : ℤ) * M0 * M0) + (q : ℤ) * M0 ^ 2 = (q : ℤ) ^ 2 * ∑ r0 ∈ Finset.range q, (f r0) ^ 2 - (q : ℤ) * M0 ^ 2; ring
  · dsimp only; have hqne : (q : ℤ) ≠ 0 := Int.ofNat_ne_zero.mpr (Nat.ne_of_gt hq)
    have hmul : ramanujanHyperplaneProj q f r0 + M0 % (q : ℤ) = (q : ℤ) * (f r0 - M0 / (q : ℤ)) := by
      unfold ramanujanHyperplaneProj; have hM := Int.mul_ediv_add_emod M0 (q : ℤ)
      calc (q : ℤ) * f r0 - M0 + M0 % (q : ℤ) = (q : ℤ) * f r0 - ((q : ℤ) * (M0 / (q : ℤ)) + M0 % (q : ℤ)) + M0 % (q : ℤ) := by rw [hM]
        _ = (q : ℤ) * (f r0 - M0 / (q : ℤ)) := by ring
    exact ⟨hmul, by rw [hmul, Int.mul_ediv_cancel_left _ hqne]; ring, by rw [hmul]; exact Int.mul_emod_right _ _⟩
/-- Localized incomplete-window tail parabola `q * r_tail * (q - r_tail)`, `4 E_tail ≤ q^3`, `W_30` tower, and homomorphic dot product. -/
theorem localized_tail_parabola_w30_tower_and_homomorphic_dot :
    (∀ q Q_frames r_tail : ℤ, r_tail * (q * (Q_frames + 1) - (q * Q_frames + r_tail)) ^ 2 + (q - r_tail) * (q * Q_frames - (q * Q_frames + r_tail)) ^ 2 = q * r_tail * (q - r_tail)) ∧
    (∀ {q r_tail : ℤ}, 0 ≤ r_tail → r_tail ≤ q → 0 ≤ q * r_tail * (q - r_tail) ∧ 4 * (q * r_tail * (q - r_tail)) ≤ q ^ 3) ∧
    (((64 : ℕ) / 6 = 10 ∧ 64 % 6 = 4 ∧ 6 * 4 * (6 - 4) = 48) ∧ ((256 : ℕ) / 6 = 42 ∧ 256 % 6 = 4 ∧ 6 * 4 * (6 - 4) = 48) ∧
      ((64 : ℕ) / 30 = 2 ∧ 64 % 30 = 4 ∧ 30 * 4 * (30 - 4) = 3120) ∧ ((256 : ℕ) / 30 = 8 ∧ 256 % 30 = 16 ∧ 30 * 16 * (30 - 16) = 6720)) ∧
    (∀ i : ℕ, let j30 := i / 30; let u30 := i % 30; let c5 := u30 / 6; let u6 := u30 % 6; let c3 := u6 / 2; let a2 := u6 % 2
      u30 < 30 ∧ c5 < 5 ∧ u6 < 6 ∧ c3 < 3 ∧ a2 < 2 ∧ u30 = 6 * c5 + 2 * c3 + a2 ∧ i = 6 * (5 * j30 + c5) + u6 ∧ i = 2 * (3 * (5 * j30 + c5) + c3) + a2) ∧
    (∀ (w laneAnchor d : ℤ), decodeLaneWeight (encodeLaneWeight w laneAnchor d) d = w) ∧
    (∀ (I : Finset ℕ) (q : ℕ) (d : ℤ) (x w laneAnchor : ℕ → ℤ), (∑ i ∈ I, x i * laneAnchor (i % q)) +
      d * ((∑ i ∈ I, x i * ((w i - laneAnchor (i % q)) / d)) + (∑ i ∈ I, x i * ((w i - laneAnchor (i % q)) % d)) / d) +
      (∑ i ∈ I, x i * ((w i - laneAnchor (i % q)) % d)) % d = ∑ i ∈ I, x i * w i) := by
  refine ⟨fun _ _ _ => by ring, fun {q r_tail} hr0 hrq => ?_, ⟨⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩⟩, fun i => ?_,
    fun w laneAnchor d => by unfold decodeLaneWeight encodeLaneWeight; linarith [Int.mul_ediv_add_emod (w - laneAnchor) d], fun I q d x w laneAnchor => ?_⟩
  · have hq : 0 ≤ q := le_trans hr0 hrq; have hsq : 0 ≤ q * (2 * r_tail - q) ^ 2 := mul_nonneg hq (sq_nonneg _)
    have hid : q ^ 3 - 4 * (q * r_tail * (q - r_tail)) = q * (2 * r_tail - q) ^ 2 := by ring
    exact ⟨mul_nonneg (mul_nonneg hq hr0) (sub_nonneg.mpr hrq), by linarith [hid, hsq]⟩
  · dsimp only; have hu30 : i % 30 < 30 := Nat.mod_lt i (by norm_num); have hu6 : (i % 30) % 6 < 6 := Nat.mod_lt _ (by norm_num)
    have hd1 := Nat.div_add_mod i 30; have hd2 := Nat.div_add_mod (i % 30) 6; have hd3 := Nat.div_add_mod ((i % 30) % 6) 2
    exact ⟨hu30, Nat.div_lt_of_lt_mul (by linarith), hu6, Nat.div_lt_of_lt_mul (by linarith), Nat.mod_lt _ (by norm_num),
      by linarith [hd2, hd3], by linarith [hd1, hd2], by linarith [hd1, hd2, hd3]⟩
  · set L_tot := ∑ i ∈ I, x i * laneAnchor (i % q); set Q_tot := ∑ i ∈ I, x i * ((w i - laneAnchor (i % q)) / d)
    set R_tot := ∑ i ∈ I, x i * ((w i - laneAnchor (i % q)) % d)
    have hqr : d * Q_tot + R_tot = ∑ i ∈ I, x i * (w i - laneAnchor (i % q)) := by
      dsimp only [Q_tot, R_tot]; rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by
        calc d * (x i * ((w i - laneAnchor (i % q)) / d)) + x i * ((w i - laneAnchor (i % q)) % d) = x i * (d * ((w i - laneAnchor (i % q)) / d) + (w i - laneAnchor (i % q)) % d) := by ring
          _ = x i * (w i - laneAnchor (i % q)) := by rw [Int.mul_ediv_add_emod]
    calc L_tot + d * (Q_tot + R_tot / d) + R_tot % d = L_tot + (d * Q_tot + (d * (R_tot / d) + R_tot % d)) := by ring
      _ = L_tot + ∑ i ∈ I, x i * (w i - laneAnchor (i % q)) := by rw [Int.mul_ediv_add_emod, hqr]
      _ = ∑ i ∈ I, x i * w i := by dsimp only [L_tot]; rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring

-- SECTION 4: PURE-`ℤ`/`ℚ` BOUNDED-VARIATION & INDEXED ABEL SUMMATION, QSE EQUIDISTRIBUTION & BUNDLE
/-- Zero-indexed prefix partial sum `A_n = ∑_{k=0}^{n-1} a_k`. -/
def partialSum {R : Type*} [AddCommMonoid R] (a : ℕ → R) (n : ℕ) : R := ∑ k ∈ Finset.range n, a k
private theorem sum_Ioc_succ_top_local {M : Type*} [AddCommMonoid M] {a b : ℕ} (hab : a ≤ b) (f : ℕ → M) :
    ∑ k ∈ Finset.Ioc a (b + 1), f k = (∑ k ∈ Finset.Ioc a b, f k) + f (b + 1) := by
  have hmem : b + 1 ∉ Finset.Ioc a b := by simp only [Finset.mem_Ioc, not_and, not_le]; intro _; exact Nat.lt_succ_self b
  have heq : Finset.Ioc a (b + 1) = insert (b + 1) (Finset.Ioc a b) := by
    ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; constructor
    · rintro ⟨hax, hxb⟩; exact (Nat.eq_or_lt_of_le hxb).elim Or.inl fun hlt => Or.inr ⟨hax, Nat.le_of_lt_succ hlt⟩
    · rintro (rfl | ⟨hax, hxb⟩)
      · exact ⟨by linarith, le_rfl⟩
      · exact ⟨hax, by linarith⟩
  rw [heq, Finset.sum_insert hmem, add_comm]
private theorem int_abs_mul (x y : ℤ) : |x * y| = |x| * |y| := by
  rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy
  · rw [abs_of_nonneg hx, abs_of_nonneg hy, abs_of_nonneg (mul_nonneg hx hy)]
  · rw [abs_of_nonneg hx, abs_of_nonpos hy, abs_of_nonpos (by nlinarith)]; ring
  · rw [abs_of_nonpos hx, abs_of_nonneg hy, abs_of_nonpos (by nlinarith)]; ring
  · rw [abs_of_nonpos hx, abs_of_nonpos hy, abs_of_nonneg (by nlinarith)]; ring
private theorem rat_abs_mul (x y : ℚ) : |x * y| = |x| * |y| := by
  rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy
  · rw [abs_of_nonneg hx, abs_of_nonneg hy, abs_of_nonneg (mul_nonneg hx hy)]
  · rw [abs_of_nonneg hx, abs_of_nonpos hy, abs_of_nonpos (by nlinarith)]; ring
  · rw [abs_of_nonpos hx, abs_of_nonneg hy, abs_of_nonpos (by nlinarith)]; ring
  · rw [abs_of_nonpos hx, abs_of_nonpos hy, abs_of_nonneg (by nlinarith)]; ring
/-- Zero-indexed discrete Abel summation by parts (`ℤ`/`ℚ`) and pure `ℤ`/`ℚ` triangle bounds (`n = m + 1`). -/
theorem abel_summation_by_parts_range {R : Type*} [CommRing R] (a b : ℕ → R) (m : ℕ) :
    ∑ k ∈ Finset.range (m + 1), a k * b k = partialSum a (m + 1) * b m + ∑ k ∈ Finset.range m, partialSum a (k + 1) * (b k - b (k + 1)) := by
  induction m with | zero => simp [partialSum] | succ n ih => rw [Finset.sum_range_succ, ih, Finset.sum_range_succ, (show partialSum a (n + 2) = partialSum a (n + 1) + a (n + 1) from Finset.sum_range_succ a (n + 1))]; ring
theorem abel_abs_bound_range_int_and_rat (m : ℕ) :
    (∀ a b : ℕ → ℤ, |∑ k ∈ Finset.range (m + 1), a k * b k| ≤ |partialSum a (m + 1)| * |b m| + ∑ k ∈ Finset.range m, |partialSum a (k + 1)| * |b k - b (k + 1)|) ∧
    (∀ a b : ℕ → ℚ, |∑ k ∈ Finset.range (m + 1), a k * b k| ≤ |partialSum a (m + 1)| * |b m| + ∑ k ∈ Finset.range m, |partialSum a (k + 1)| * |b k - b (k + 1)|) :=
  ⟨fun a b => by rw [abel_summation_by_parts_range a b m]; exact (abs_add_le _ _).trans (add_le_add (int_abs_mul _ _).le ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ => (int_abs_mul _ _).le))),
   fun a b => by rw [abel_summation_by_parts_range a b m]; exact (abs_add_le _ _).trans (add_le_add (rat_abs_mul _ _).le ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ => (rat_abs_mul _ _).le)))⟩
/-- Offset-interval `(M, N]` discrete Abel summation by parts over any `CommRing`. -/
theorem abel_summation_Ioc {R : Type*} [CommRing R] (a b : ℕ → R) (M N : ℕ) (hMN : M ≤ N) :
    ∑ n ∈ Finset.Ioc M N, a n * b n = (∑ n ∈ Finset.Ioc M N, a n) * b N - ∑ k ∈ Finset.Ioc M (N - 1), (∑ n ∈ Finset.Ioc M k, a n) * (b (k + 1) - b k) := by
  induction N, hMN using Nat.le_induction with
  | base => simp only [Finset.Ioc_eq_empty_of_le (le_rfl : M ≤ M), Finset.Ioc_eq_empty_of_le (Nat.sub_le M 1), Finset.sum_empty, zero_mul, sub_zero]
  | succ N hMN ih =>
    rw [sum_Ioc_succ_top_local hMN, sum_Ioc_succ_top_local hMN, Nat.add_sub_cancel]
    rcases Nat.eq_or_lt_of_le hMN with rfl | hMN'
    · simp only [Finset.Ioc_eq_empty_of_le (le_rfl : M ≤ M), Finset.sum_empty, zero_add, sub_zero]
    · have hsplit := sum_Ioc_succ_top_local (Nat.le_sub_one_of_lt hMN') (fun k => (∑ n ∈ Finset.Ioc M k, a n) * (b (k + 1) - b k))
      rw [Nat.sub_add_cancel (Nat.one_le_of_lt hMN')] at hsplit; rw [hsplit, ih]; ring
/-- Pure-`ℚ` per-cutoff indexed Abel bound and uniform bounded-variation Abel bound on `(M, N]`. -/
theorem abel_norm_bound_indexed_and_bv_rat (a b : ℕ → ℚ) (M N : ℕ) (hMN : M ≤ N) :
    (∀ c : ℕ → ℚ, (∀ k, 0 ≤ c k) → (∀ k ∈ Finset.Ioc M N, |∑ n ∈ Finset.Ioc M k, a n| ≤ c k) → (∀ k, 0 ≤ b k) → (∀ k, M ≤ k → k < N → b k ≤ b (k + 1)) →
      |∑ n ∈ Finset.Ioc M N, a n * b n| ≤ c N * b N + ∑ k ∈ Finset.Ioc M (N - 1), c k * (b (k + 1) - b k)) ∧
    (∀ A TV : ℚ, 0 ≤ A → 0 ≤ TV → (∀ k ∈ Finset.Ioc M N, |∑ n ∈ Finset.Ioc M k, a n| ≤ A) → (∑ k ∈ Finset.Ioc M (N - 1), |b (k + 1) - b k|) ≤ TV →
      |∑ n ∈ Finset.Ioc M N, a n * b n| ≤ A * (|b N| + TV)) := by
  refine ⟨fun c hc_nn hc hb_nn hb_inc => ?_, fun A TV hA_nn hTV_nn hA hTV => ?_⟩
  · rcases Nat.eq_or_lt_of_le hMN with rfl | hMN'
    · simp only [Finset.Ioc_eq_empty_of_le (le_rfl : M ≤ M), Finset.Ioc_eq_empty_of_le (Nat.sub_le M 1), Finset.sum_empty, abs_zero, add_zero]; exact mul_nonneg (hc_nn M) (hb_nn M)
    · rw [abel_summation_Ioc a b M N hMN, sub_eq_add_neg]; refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [rat_abs_mul, abs_of_nonneg (hb_nn N)]; exact mul_le_mul_of_nonneg_right (hc N (Finset.mem_Ioc.mpr ⟨hMN', le_rfl⟩)) (hb_nn N)
      · rw [abs_neg]; refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk => ?_)
        obtain ⟨hMk, hkN1⟩ := Finset.mem_Ioc.mp hk; have hkN : k < N := lt_of_le_of_lt hkN1 (Nat.sub_lt (lt_of_le_of_lt (Nat.zero_le M) hMN') Nat.zero_lt_one)
        have hbk : 0 ≤ b (k + 1) - b k := sub_nonneg.mpr (hb_inc k (le_of_lt hMk) hkN)
        rw [rat_abs_mul, abs_of_nonneg hbk]; exact mul_le_mul_of_nonneg_right (hc k (Finset.mem_Ioc.mpr ⟨hMk, le_of_lt hkN⟩)) hbk
  · rcases Nat.eq_or_lt_of_le hMN with rfl | hMN'
    · simp only [Finset.Ioc_eq_empty_of_le (le_rfl : M ≤ M), Finset.sum_empty, abs_zero]; exact mul_nonneg hA_nn (add_nonneg (abs_nonneg (b M)) hTV_nn)
    · rw [abel_summation_Ioc a b M N hMN, sub_eq_add_neg, mul_add]; refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [rat_abs_mul]; exact mul_le_mul_of_nonneg_right (hA N (Finset.mem_Ioc.mpr ⟨hMN', le_rfl⟩)) (abs_nonneg (b N))
      · rw [abs_neg]; refine ((Finset.abs_sum_le_sum_abs _ _).trans ?_).trans (mul_le_mul_of_nonneg_left hTV hA_nn)
        rw [Finset.mul_sum]; refine Finset.sum_le_sum fun k hk => ?_
        obtain ⟨hMk, hkN1⟩ := Finset.mem_Ioc.mp hk; have hkN : k < N := lt_of_le_of_lt hkN1 (Nat.sub_lt (lt_of_le_of_lt (Nat.zero_le M) hMN') Nat.zero_lt_one)
        rw [rat_abs_mul]; exact mul_le_mul_of_nonneg_right (hA k (Finset.mem_Ioc.mpr ⟨hMk, le_of_lt hkN⟩)) (abs_nonneg _)
/-- Order-reversing injective relabeling preserves level fiber cardinalities (`QSE-02`). -/
theorem qse_order_reversing_level_equidistribution {α : Type*} [DecidableEq α]
    (S : Finset α) (σ : α → α) (stat₁ stat₂ : α → ℕ) (L k : ℕ) (hk : k ≤ L) (hinj : Set.InjOn σ (S : Set α)) (hrev : ∀ x ∈ S, stat₂ (σ x) + stat₁ x = L) :
    ((S.image σ).filter (fun y => stat₂ y = L - k)).card = (S.filter (fun x => stat₁ x = k)).card := by
  have heq : (S.image σ).filter (fun y => stat₂ y = L - k) = (S.filter (fun x => stat₁ x = k)).image σ := by
    ext y; simp only [Finset.mem_filter, Finset.mem_image]
    exact ⟨fun ⟨⟨x, hx, hyx⟩, hy⟩ => ⟨x, ⟨hx, by have hsum := hrev x hx; rw [hyx, hy] at hsum; exact Nat.add_left_cancel (hsum.trans (Nat.sub_add_cancel hk).symm)⟩, hyx⟩,
      fun ⟨x, ⟨hx, hst⟩, hyx⟩ => ⟨⟨x, hx, hyx⟩, by have hsum := hrev x hx; rw [hyx, hst] at hsum; exact Nat.eq_sub_of_add_eq hsum⟩⟩
  rw [heq, Finset.card_image_of_injOn (hinj.mono (Finset.coe_subset.mpr (Finset.filter_subset _ S)))]

/-- **Pillar 20 (`28-M2d`) Master Bundle:** unites all promoted anchor/shear, reflected horizon/catalog, Ramanujan Parseval, and Abel gems. -/
def FiberSpaceAnchorShearAndRamanujanAbelBundle : Prop :=
  (∀ n N : ℕ, CommonAnchor n.factorial n ∧ N % n.factorial + factorialReverseGap N n = n.factorial) ∧
  (∀ {q W : ℕ}, 0 < q → Nat.Coprime W q → ∀ j Gamma a t rho : ℤ, 0 ≤ rho ∧ rho < (q : ℤ) →
    ((shearWaveCoord (q : ℤ) j Gamma (W : ℤ) a t).2 = rho ↔ t % (q : ℤ) = coprimeInversePhase q W j Gamma a rho) ∧
    (∃! s : ℤ, (0 ≤ s ∧ s < (q : ℤ)) ∧ (shearWaveCoord (q : ℤ) j Gamma (W : ℤ) a s).2 = rho)) ∧
  (∀ (M p q : ℕ) (F : Finset ℕ), (∀ z ∈ F, p * z ≤ 2 * M) → (∀ z ∈ doubleEndpointCofactors F M p q, q ∣ 2 * M) ∧ (¬ p ∣ 2 * M → ∀ z ∈ F, ¬ p ∣ 2 * M - p * z)) ∧
  (∀ (M p a b : ℕ) (P : Finset ℕ), P.card = ∑ h ∈ Finset.range (b + 1), (P.filter (fun c => reflectedHorizon M p a b c = h)).card) ∧
  (∀ (QSet USet LSet : Finset ℕ), USet ⊆ QSet → LSet ⊆ QSet → (QSet.card : ℤ) + ((USet ∩ LSet).card : ℤ) - (USet.card : ℤ) - (LSet.card : ℤ) = ((QSet \ (USet ∪ LSet)).card : ℤ)) ∧
  (∀ (q : ℕ) (f : ℕ → ℤ), ∑ r0 ∈ Finset.range q, ramanujanHyperplaneProj q f r0 = 0 ∧
    ∑ r0 ∈ Finset.range q, (ramanujanHyperplaneProj q f r0) ^ 2 = (q : ℤ) ^ 2 * (∑ r0 ∈ Finset.range q, (f r0) ^ 2) - (q : ℤ) * (∑ r ∈ Finset.range q, f r) ^ 2) ∧
  (∀ q Q_frames r_tail : ℤ, r_tail * (q * (Q_frames + 1) - (q * Q_frames + r_tail)) ^ 2 + (q - r_tail) * (q * Q_frames - (q * Q_frames + r_tail)) ^ 2 = q * r_tail * (q - r_tail)) ∧
  (∀ (m : ℕ) (a b : ℕ → ℚ), |∑ k ∈ Finset.range (m + 1), a k * b k| ≤ |partialSum a (m + 1)| * |b m| + ∑ k ∈ Finset.range m, |partialSum a (k + 1)| * |b k - b (k + 1)|) ∧
  (∀ (a b c : ℕ → ℚ) (M N : ℕ), M ≤ N → (∀ k, 0 ≤ c k) → (∀ k ∈ Finset.Ioc M N, |∑ n ∈ Finset.Ioc M k, a n| ≤ c k) →
    (∀ k, 0 ≤ b k) → (∀ k, M ≤ k → k < N → b k ≤ b (k + 1)) → |∑ n ∈ Finset.Ioc M N, a n * b n| ≤ c N * b N + ∑ k ∈ Finset.Ioc M (N - 1), c k * (b (k + 1) - b k))

/-- Unconditional proof of `FiberSpaceAnchorShearAndRamanujanAbelBundle`. -/
theorem fiberSpace_anchor_shear_and_ramanujan_abel_bundle : FiberSpaceAnchorShearAndRamanujanAbelBundle :=
  ⟨fun n N => ⟨(commonAnchor_factorial_and_phase_transport n).1, (factorial_bracket_and_vertical_shield N n).2.2.2.1⟩,
   shearBridge_natural_encode_and_coprime_phase.2.2.2,
   fun M p q F hphys => ⟨(complementary_cofactor_divisibility_laws M p q F hphys).2.2.2.1, (complementary_cofactor_divisibility_laws M p q F hphys).2.2.2.2.1⟩,
   fun M p a b P => (reflected_horizon_phase_avoid_and_band_partition M p a b P).2.2.1,
   fun QSet USet LSet hU hL => (native_catalog_closure_and_envelope_fold QSet USet LSet hU hL).1.2.2,
   fun q f => ⟨(ramanujan_hyperplane_parseval_and_qr_inversion q f).1, (ramanujan_hyperplane_parseval_and_qr_inversion q f).2.1⟩,
   localized_tail_parabola_w30_tower_and_homomorphic_dot.1, fun m a b => (abel_abs_bound_range_int_and_rat m).2 a b,
   fun a b c M N hMN hc_nn hc hb_nn hb_inc => (abel_norm_bound_indexed_and_bv_rat a b M N hMN).1 c hc_nn hc hb_nn hb_inc⟩

end
end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.FiberSpaceAnchorShearAndRamanujanAbelGemsBridge
