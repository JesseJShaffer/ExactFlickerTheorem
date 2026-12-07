module

public import Goldbach.Research.SemiprimeDifference
public import Goldbach.OtherLocalLawsAndLimits
import Mathlib.Tactic.NormNum.Prime

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.CosetContinuation

@[expose] public section

open limits.PrimeToPrimeComplementRelationships (GoldbachPrimePair)

/-- A radius divisible by exactly the wheel primes that do not divide M. -/
def wheelRadius (W M : ℕ) : ℕ :=
  ∏ d ∈ W.primeFactors.filter (fun q => ¬ q ∣ M), d

theorem dvd_wheelRadius_iff {W M d : ℕ} (hW : 0 < W) (hd : Nat.Prime d) (hdW : d ∣ W) :
    d ∣ wheelRadius W M ↔ ¬ d ∣ M := by
  unfold wheelRadius
  rw [hd.prime.dvd_finsetProd_iff]
  constructor
  · rintro ⟨q, hq, hdq⟩
    obtain ⟨hqW, hqM⟩ := Finset.mem_filter.mp hq
    exact ((Nat.prime_dvd_prime_iff_eq hd (Nat.prime_of_mem_primeFactors hqW)).mp hdq) ▸ hqM
  · intro h
    exact ⟨d, Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hd, hdW, hW.ne'⟩, h⟩, dvd_refl d⟩

/-- Two nonnegative representatives of M+r and M-r are simultaneously units modulo W. -/
theorem wheelRadius_clears_both {W M : ℕ} (hW : 0 < W) :
    let r := wheelRadius W M
    (M+r).Coprime W ∧ (M+(W-1)*r).Coprime W := by
  dsimp only
  let r := wheelRadius W M
  change (M+r).Coprime W ∧ (M+(W-1)*r).Coprime W
  have hsum : (W-1)*r+r = W*r := by
    nlinarith [congrArg (· * r) (Nat.sub_add_cancel hW)]
  constructor
  · by_contra h
    obtain ⟨d, hd, hplus, hdW⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
    have hr : d ∣ r ↔ ¬ d ∣ M := dvd_wheelRadius_iff hW hd hdW
    by_cases hM : d ∣ M
    · exact (hr.mp ((Nat.dvd_add_right hM).mp hplus)) hM
    · exact hM ((Nat.dvd_add_left (hr.mpr hM)).mp hplus)
  · by_contra h
    obtain ⟨d, hd, hminus, hdW⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
    have hr : d ∣ r ↔ ¬ d ∣ M := dvd_wheelRadius_iff hW hd hdW
    by_cases hM : d ∣ M
    · have hpart := (Nat.dvd_add_right hM).mp hminus
      have htotal : d ∣ (W-1)*r+r := hsum ▸ dvd_mul_of_dvd_left hdW r
      exact (hr.mp ((Nat.dvd_add_right hpart).mp htotal)) hM
    · exact hM ((Nat.dvd_add_left (dvd_mul_of_dvd_right (hr.mpr hM) (W-1))).mp hminus)

private theorem composite_from_sum {d n : ℕ} (hd : 2 ≤ d) (hlt : d < n)
    (h : d ∣ n + d) : ¬ Nat.Prime n := by
  intro hp
  have hdiv := (Nat.dvd_add_left (dvd_refl d)).mp h
  rcases hp.eq_one_or_self_of_dvd d hdiv with h | h <;> linarith

/-- Translate the midpoint by at most one wheel beyond R+3. This keeps the
    common multiple used for the two blocked windows exponentially bounded in R. -/
theorem exists_window_shift {W : ℕ} (hW : 0 < W) (M R : ℕ) :
    ∃ b : ℕ, R+3 ≤ b ∧ b ≤ R+3+W ∧ W ∣ M+b := by
  let s := M+R+3
  refine ⟨R+3+(W-s%W), Nat.le_add_right (R+3) (W-s%W),
    Nat.add_le_add_left (Nat.sub_le W (s%W)) (R+3), ?_⟩
  have hmod := Nat.mod_lt s hW
  have heq : M+(R+3+(W-s%W)) = W*(s/W+1) := by
    have hdiv : W * (s / W) + s % W = s := Nat.div_add_mod s W
    have hsub : s % W + (W - s % W) = W := Nat.add_sub_of_le (Nat.le_of_lt hmod)
    calc
      M + (R + 3 + (W - s % W)) = s + (W - s % W) :=
        (Nat.add_assoc M (R + 3) (W - s % W)).symm.trans
          (congrArg (· + (W - s % W)) (Nat.add_assoc M R 3).symm)
      _ = W * (s / W) + s % W + (W - s % W) := congrArg (· + (W - s % W)) hdiv.symm
      _ = W * (s / W) + (s % W + (W - s % W)) := Nat.add_assoc _ _ _
      _ = W * (s / W) + W := congrArg (W * (s / W) + ·) hsub
      _ = W * (s / W + 1) := by rw [Nat.mul_add, Nat.mul_one]
  exact ⟨s/W+1, heq⟩

/-- All sufficiently large midpoints in the indicated progression have both
    windows blocked, regardless of whether they possess a Goldbach pair. -/
theorem both_windows_composite_of_lcm_dvd {N b R : ℕ} (hbR : R+3 ≤ b)
    (hlarge : 3*b+R < N) (hf : (Finset.Icc 1 (2*b+R)).lcm id ∣ N+b) :
    (∀ a ≤ R, ¬ Nat.Prime (2*N-a)) ∧
      (∀ r ≤ R, ¬ Nat.Prime (N-r) ∧ ¬ Nat.Prime (N+r)) := by
  have hcover (d : ℕ) (hlo : 0 < d) (hhi : d ≤ 2*b+R) : d ∣ N+b :=
    (Finset.dvd_lcm (f := id) (Finset.mem_Icc.mpr ⟨hlo, hhi⟩)).trans hf
  constructor
  · intro a ha
    have haN : 2*N-a+a = 2*N := Nat.sub_add_cancel (by linarith)
    apply composite_from_sum (d := 2*b+a) (by linarith) (by linarith)
    have h := dvd_mul_of_dvd_left (hcover (2*b+a) (by linarith) (by linarith)) 2
    simpa only [show 2*N-a+(2*b+a) = (N+b)*2 by linarith] using h
  · intro r hr
    constructor
    · have hrN : N-r+r = N := Nat.sub_add_cancel (by linarith)
      apply composite_from_sum (d := b+r) (by linarith) (by linarith)
      simpa only [show N-r+(b+r) = N+b by linarith] using hcover (b+r) (by linarith) (by linarith)
    · have hrb : b-r+r = b := Nat.sub_add_cancel (by linarith)
      apply composite_from_sum (d := b-r) (by linarith) (by linarith)
      simpa only [show N+r+(b-r) = N+b by linarith] using hcover (b-r) (by linarith) (by linarith)

open OtherLocalLawsAndLimits (isPrimeSqrtExec isPrimeSqrtExec_eq_true_iff_prime)

private def windowTripleComp740648 (i : ℕ) : Bool :=
  if Nat.ble i 35 then
    !isPrimeSqrtExec (740648 - i) && !isPrimeSqrtExec (370324 - i) && !isPrimeSqrtExec (370324 + i)
  else true

private def windowTree740648 : ℕ → ℕ → Bool
  | 0, s => windowTripleComp740648 s
  | d + 1, s => windowTree740648 d s && windowTree740648 d (s + 2 ^ d)

private theorem windowTree740648_sound :
    ∀ d s i : ℕ, windowTree740648 d s = true → s ≤ i → i < s + 2 ^ d →
      windowTripleComp740648 i = true
  | 0, s, i, h, hlo, hhi => by
    have : i = s := le_antisymm (Nat.lt_succ_iff.mp hhi) hlo
    rwa [this]
  | d + 1, s, i, h, hlo, hhi => by
    simp only [windowTree740648, Bool.and_eq_true] at h
    rcases lt_or_ge i (s + 2 ^ d) with hlt | hge
    · exact windowTree740648_sound d s i h.1 hlo hlt
    · exact windowTree740648_sound d (s + 2 ^ d) i h.2 hge (by rw [pow_succ] at hhi; linarith)

private theorem windows_740648_chunk0 : windowTree740648 4 0 = true := rfl
private theorem windows_740648_chunk1 : windowTree740648 4 16 = true := rfl
private theorem windows_740648_chunk2 : windowTree740648 3 32 = true := rfl

/-- A prime odd core on the E8 rail whose boundary and central windows are
    empty through 35. The interior rectangle has prime sides 67 and 740581. -/
theorem prime_core_pair_at_740648 :
    740648 = 8*92581 ∧ Nat.Prime 92581 ∧
    (∃ G : GoldbachPrimePair 740648, G.p₁ = 67 ∧ G.p₂ = 740581) ∧
    ∀ i ≤ 35, ¬ Nat.Prime (740648-i) ∧ ¬ Nat.Prime (370324-i) ∧ ¬ Nat.Prime (370324+i) := by
  refine ⟨rfl, by norm_num, ?_, ?_⟩
  · exact ⟨⟨67, 740581, by change Nat.Prime 67; norm_num,
      by change Nat.Prime 740581; norm_num, by norm_num, rfl⟩, rfl, rfl⟩
  · intro i hi
    have htri : windowTripleComp740648 i = true := by
      rcases lt_or_ge i 16 with h16 | h16
      · exact windowTree740648_sound 4 0 i windows_740648_chunk0 (Nat.zero_le i) h16
      · rcases lt_or_ge i 32 with h32 | h32
        · exact windowTree740648_sound 4 16 i windows_740648_chunk1 h16 h32
        · exact windowTree740648_sound 3 32 i windows_740648_chunk2 h32
            (by change i < 40; linarith)
    have hble : Nat.ble i 35 = true := Nat.ble_eq_true_of_le hi
    simp only [windowTripleComp740648, hble, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true'] at htri
    have hcomp {n : ℕ} (hf : isPrimeSqrtExec n = false) : ¬ Nat.Prime n :=
      fun hp => Bool.noConfusion (hf.symm.trans ((isPrimeSqrtExec_eq_true_iff_prime n).mpr hp))
    exact ⟨hcomp htri.1.1, hcomp htri.1.2, hcomp htri.2⟩

end
end ExactFlickerTheorem.Goldbach.Research.CosetContinuation
