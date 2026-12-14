module

public import RiemannHypothesis.Research.SmoothInverseFlickerWeilDCACBridge
public import Goldbach.Research.PairedContinuation.ExactSpeciesKFlexpAndCardanoBandUnificationBridge
public import RiemannHypothesis.Research.DualCrescentFlickerBeltramiAndEulerBallBridge
public import RiemannHypothesis.Research.NodeTargetedWeilWitnessAndNewtonianTailBridge
public import ExactSpecies.RSC_canonicalDefinitions
public import Topologies.FiveUP_WaveShear_Quotient_CRT_BridgeGuard

set_option autoImplicit false

namespace ExactFlickerTheorem.RiemannHypothesis.Research.TypedFPSKSchurContractionAndNewtonianTailBridge

open Complex Matrix Set Real
open scoped BigOperators Matrix
open ExactFlickerTheorem.Topologies.Domains.SignedIntegerDomains (GaussInt gaussI gaussNormSq chi4Int)
open ExactFlickerTheorem.Topologies.Domains.ExactExponentDomains_PrimeEx (eDepthExec eDepthExec_spec eDepthExec_mul primeDivisorSupport mem_primeDivisorSupport_iff bigOmega)
open ExactFlickerTheorem.Topologies.FiveUP_WaveShear_Quotient_CRT_BridgeGuard (WaveShearQuotientWitness mkWaveShearQuotientWitness)
open ExactFlickerTheorem.ExactSpecies.RSC_canonicalDefinitions (IndexedRSC5Tuple indexedRSC5Of)
open ExactFlickerTheorem.ExactSpecies.ExactSpecies_canonicalDefinitions (exactSpeciesOf)
open ExactFlickerTheorem.RiemannHypothesis.Research.ERHComplexTrivialZerosQAMAndIntegralB4Bridge (u085 inOpenCrescent085)
open ExactFlickerTheorem.RiemannHypothesis.Research.DualCrescentFlickerBeltramiAndEulerBallBridge (newtonianDisk085 newtonianCircle085 u085_newtonian_exponent_pencil dirichletL_crescent_zeroFree_of_eulerTail_unitBall)
open ExactFlickerTheorem.RiemannHypothesis.Research.NodeTargetedWeilWitnessAndNewtonianTailBridge (eulerTailHigherPowerAt newtonian_k_ge_2_euler_tail_abs_bound)
open ExactFlickerTheorem.RiemannHypothesis.Research.SmoothInverseFlickerWeilDCACBridge (quadForm whitened_dc_ac_psd_of_rayleigh_ge_neg_one congruence_preserves_posDef_and_rayleigh_spectrum commuting_involution_schur_block_diagonalization)
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation.ExactSpeciesKFlexpAndCardanoBandUnificationBridge (gauss_dihedral_d4_order_eight_relations)

@[expose] public section

/-! # Run 24 (`25-M1a`) — Typed `FPSK` Carrier, `5iBER` Schur Contraction & Newtonian Tail Bridge
Quarantined `ℝ`/`ℂ` bridge (`LAW-5`, `< 440`L, purely finite-sum / cpow-series, zero continuous measure imports):
1. `V3-RH-01`: Lossless typed `FPSK` `(t_wave, r_slot, u_cof, rem, species5, depth_e, base_p)` (`0` collisions,
   `#013` alignment, slot-13 `43/133/343/49`), Gaussian norm-5/25 separation, `0`-leakage `E_+ ⊕ E_-` & Mod-12 `V_4` Schur;
2. `V3-RH-02`: Direct quadratic-form whitened contraction (`0` matrix square root, explicit `0 < xᵀ W_full x` per
   `R35-GUARD-W1-02`), congruence invariance, and `#026` stratum split `S = S_2 ⊔ S_{23} ⊔ S_low` (`bigOmega` locks);
3. Analytic Newtonian Flicker Atom `ln p / (p^s - 1)` geometric/Euler weld onto `14A-M1` and `15-M4`. -/

private lemma forall_fin4 {P : Fin 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) : ∀ i : Fin 4, P i :=
  Fin.forall_iff_succ.mpr ⟨h0, Fin.forall_iff_succ.mpr ⟨h1, Fin.forall_iff_succ.mpr ⟨h2, Fin.forall_iff_succ.mpr ⟨h3, fun i => i.elim0⟩⟩⟩⟩
private lemma forall_fin12 {P : Fin 12 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) (h5 : P 5) (h6 : P 6) (h7 : P 7) (h8 : P 8) (h9 : P 9) (h10 : P 10) (h11 : P 11) : ∀ i : Fin 12, P i :=
  Fin.forall_iff_succ.mpr ⟨h0, Fin.forall_iff_succ.mpr ⟨h1, Fin.forall_iff_succ.mpr ⟨h2, Fin.forall_iff_succ.mpr ⟨h3, Fin.forall_iff_succ.mpr ⟨h4, Fin.forall_iff_succ.mpr ⟨h5, Fin.forall_iff_succ.mpr ⟨h6, Fin.forall_iff_succ.mpr ⟨h7, Fin.forall_iff_succ.mpr ⟨h8, Fin.forall_iff_succ.mpr ⟨h9, Fin.forall_iff_succ.mpr ⟨h10, Fin.forall_iff_succ.mpr ⟨h11, fun i => i.elim0⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

-- SECTION 1: `V3-RH-01` TYPED `FPSK`, GAUSSIAN SEPARATION & `5iBER` SCHUR

/-- Lossless typed `FPSK` carrier bundling `#013` grid/cofactor coordinates, `#026` 5-tuple, depth, and base prime. -/
structure TypedFPSKRecord where
  t_wave : ℕ
  r_slot : ℕ
  u_cof : ℕ
  rem : ℕ
  species5 : IndexedRSC5Tuple
  depth_e : ℕ
  base_p : ℕ
/-- Canonical constructor of `TypedFPSKRecord` at wave anchor `W` and probe divisor `d`. -/
def mkTypedFPSKRecord (W d n : ℕ) : TypedFPSKRecord :=
  { t_wave := n / W, r_slot := n % W, u_cof := n / d, rem := n % d, species5 := indexedRSC5Of n, depth_e := eDepthExec n d, base_p := if 2 ≤ n then n.minFac else 1 }
/-- Lossless 2D Gaussian typed `FPSK` record with norm, coordinate signs, chiral sign, and depth. -/
structure TypedGaussFPSKRecord where
  re : ℤ
  im : ℤ
  normSq : ℤ
  signRe : ℤ
  signIm : ℤ
  chiralSign : ℤ
  depth_g : ℕ
/-- Canonical constructor of `TypedGaussFPSKRecord` from `z : GaussInt` and Gaussian depth `depth_g`. -/
def mkTypedGaussFPSKRecord (z : GaussInt) (depth_g : ℕ) : TypedGaussFPSKRecord :=
  { re := z.re, im := z.im, normSq := gaussNormSq z, signRe := if 0 < z.re then 1 else if z.re < 0 then -1 else 0,
    signIm := if 0 < z.im then 1 else if z.im < 0 then -1 else 0, chiralSign := if 0 < z.re - z.im then 1 else if z.re - z.im < 0 then -1 else 0, depth_g := depth_g }

/-- **Typed `FPSK` Zero-Collision Injectivity & `#013` Witness Alignment:** -/
theorem typedFPSKRecord_injective {W d : ℕ} (hW : 1 ≤ W) :
    Function.Injective (mkTypedFPSKRecord W d) ∧
    (∀ n : ℕ, W * (mkTypedFPSKRecord W d n).t_wave + (mkTypedFPSKRecord W d n).r_slot = n ∧
      d * (mkTypedFPSKRecord W d n).u_cof + (mkTypedFPSKRecord W d n).rem = n) ∧
    (1 ≤ d → ∀ n : ℕ, ∃ w : WaveShearQuotientWitness, w.A = W ∧ w.d = d ∧
      w.t_wave = (mkTypedFPSKRecord W d n).t_wave ∧ w.r_slot = (mkTypedFPSKRecord W d n).r_slot ∧
      w.u_cof = (mkTypedFPSKRecord W d n).u_cof ∧ w.rem = (mkTypedFPSKRecord W d n).rem ∧ w.cardinal = n) ∧
    ((mkTypedFPSKRecord 30 7 43).r_slot = 13 ∧ (mkTypedFPSKRecord 30 7 133).r_slot = 13 ∧ (mkTypedFPSKRecord 30 7 343).r_slot = 13) := by
  have hrec : ∀ n : ℕ, W * (mkTypedFPSKRecord W d n).t_wave + (mkTypedFPSKRecord W d n).r_slot = n ∧
      d * (mkTypedFPSKRecord W d n).u_cof + (mkTypedFPSKRecord W d n).rem = n := fun n => ⟨Nat.div_add_mod n W, Nat.div_add_mod n d⟩
  refine ⟨fun n₁ n₂ h => by rw [← (hrec n₁).1, ← (hrec n₂).1, congrArg TypedFPSKRecord.t_wave h, congrArg TypedFPSKRecord.r_slot h],
    hrec, fun hd n => ?_, ⟨rfl, rfl, rfl⟩⟩
  obtain ⟨w, hwA, hwd, hwc, hqr⟩ := mkWaveShearQuotientWitness W hW d hd n
  have h1 := hwc; unfold WaveShearQuotientWitness.cardinal at h1; rw [hwA] at h1; have hrlt : w.r_slot < W := hwA ▸ w.hr_lt
  refine ⟨w, hwA, hwd, ?_, ?_, congrArg Prod.fst hqr, congrArg Prod.snd hqr, hwc⟩
  · have hdiv := congrArg (· / W) h1; rwa [add_comm, Nat.add_mul_div_left _ _ hW, Nat.div_eq_of_lt hrlt, zero_add] at hdiv
  · have hmod := congrArg (· % W) h1; rwa [Nat.mul_add_mod, Nat.mod_eq_of_lt hrlt] at hmod

private lemma eDepthExec_eq_iff_dvd {n p e : ℕ} (hn : 1 ≤ n) (hp : 2 ≤ p) : eDepthExec n p = e ↔ p ^ e ∣ n ∧ ¬ (p ^ (e + 1) ∣ n) := by
  obtain ⟨hd, hnot⟩ := eDepthExec_spec hn hp
  exact ⟨fun h => h ▸ ⟨hd, hnot⟩, fun ⟨h1, h2⟩ => le_antisymm (by by_contra hgt; exact h2 (dvd_trans (pow_dvd_pow p (Nat.succ_le_of_lt (Nat.lt_of_not_ge hgt))) hd))
    (by by_contra hgt; exact hnot (dvd_trans (pow_dvd_pow p (Nat.succ_le_of_lt (Nat.lt_of_not_ge hgt))) h1))⟩
private lemma eDepthExec_prime_pow_local {p e : ℕ} (hp : Nat.Prime p) : eDepthExec (p ^ e) p = e :=
  (eDepthExec_eq_iff_dvd (pow_pos hp.pos e) hp.two_le).mpr ⟨dvd_rfl, fun hd => by have := Nat.le_of_dvd (pow_pos hp.pos e) hd; rw [pow_succ] at this; nlinarith [pow_pos hp.pos e, hp.one_lt]⟩
private lemma indexedRSC5Of_prime_pow_local {p e : ℕ} (hp : Nat.Prime p) (he : 1 ≤ e) : indexedRSC5Of (p ^ e) =
    { k := ExactSpecies.PrimeEX.PrimeExDefinitions.linExp e, j := ExactSpecies.PrimeEX.PrimeExDefinitions.sqInd e,
      j0 := ExactSpecies.PrimeEX.PrimeExDefinitions.sqInd e - ExactSpecies.PrimeEX.PrimeExDefinitions.sharedInd e,
      ell := ExactSpecies.PrimeEX.PrimeExDefinitions.cbExp e, c0 := ExactSpecies.PrimeEX.PrimeExDefinitions.cbExp e - ExactSpecies.PrimeEX.PrimeExDefinitions.sharedInd e,
      s := ExactSpecies.PrimeEX.PrimeExDefinitions.sharedInd e, B := ExactSpecies.PrimeEX.PrimeExDefinitions.sqExp e } := by
  have hsup : primeDivisorSupport (p ^ e) = {p} := by
    ext q; rw [mem_primeDivisorSupport_iff (pow_pos hp.pos e), Finset.mem_singleton]
    exact ⟨fun ⟨hq, hd⟩ => (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hd), fun h => by subst h; exact ⟨hp, dvd_pow_self _ (by linarith)⟩⟩
  unfold indexedRSC5Of ExactSpecies.PrimeEX.DehydratingPrimeEx.primeSupportFinset; rw [hsup]; simp [eDepthExec_prime_pow_local hp]
private lemma minFac_eq_seven {n : ℕ} (h7 : 7 ∣ n) (hn2 : ¬ 2 ∣ n) (hn3 : ¬ 3 ∣ n) (hn5 : ¬ 5 ∣ n) : n.minFac = 7 := by
  have hle := Nat.minFac_le_of_dvd (by norm_num) h7; have hdvd := Nat.minFac_dvd n
  have hpr : Nat.Prime n.minFac := Nat.minFac_prime (fun h1 => by rw [h1] at h7; exact (by norm_num : ¬ 7 ∣ 1) h7)
  refine le_antisymm hle (by_contra fun hlt => ?_); have hlt' := Nat.lt_of_not_ge hlt
  rcases Nat.eq_or_lt_of_le hpr.two_le with h | h; { rw [← h] at hdvd; exact hn2 hdvd }
  rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt h) with h | h; { rw [← h] at hdvd; exact hn3 hdvd }
  rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt h) with h | h; { rw [← h] at hpr; norm_num at hpr }
  rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt h) with h | h; { rw [← h] at hdvd; exact hn5 hdvd }
  have h6 : n.minFac = 6 := le_antisymm (Nat.le_of_lt_succ hlt') (Nat.succ_le_of_lt h); rw [h6] at hpr; norm_num at hpr
private lemma base_p_of_two_le {W d n : ℕ} (h : 2 ≤ n) : (mkTypedFPSKRecord W d n).base_p = n.minFac := by simp only [mkTypedFPSKRecord, h, ite_true]

/-- **Slot-13 Typed `FPSK` Separation at `W = 30, d = 7` (`43, 133, 343` vs `49`):** -/
theorem slot13_typedFPSK_separation_witnesses :
    let r43 := mkTypedFPSKRecord 30 7 43; let r133 := mkTypedFPSKRecord 30 7 133; let r343 := mkTypedFPSKRecord 30 7 343; let r49 := mkTypedFPSKRecord 30 7 49
    [r43, r133, r343, r49].Nodup ∧ (r43.r_slot = 13 ∧ r133.r_slot = 13 ∧ r343.r_slot = 13 ∧ r49.r_slot = 19) ∧
    (r43.u_cof = 6 ∧ r43.rem = 1 ∧ r43.depth_e = 0 ∧ r43.base_p = 43 ∧ exactSpeciesOf 43 = .P_A) ∧
    (r133.u_cof = 19 ∧ r133.rem = 0 ∧ r133.depth_e = 1 ∧ r133.base_p = 7 ∧ exactSpeciesOf 133 = .P_B) ∧
    (r343.u_cof = 49 ∧ r343.rem = 0 ∧ r343.depth_e = 3 ∧ r343.base_p = 7 ∧ exactSpeciesOf 343 = .C_A) ∧
    (r49.u_cof = 7 ∧ r49.rem = 0 ∧ r49.depth_e = 2 ∧ r49.base_p = 7 ∧ exactSpeciesOf 49 = .SQ_A) := by
  have hp7 : Nat.Prime 7 := (by norm_num); have hp19 : Nat.Prime 19 := (by norm_num); have hp43 : Nat.Prime 43 := (by norm_num)
  have hi133 : indexedRSC5Of 133 = { k := 2, j := 0, j0 := 0, ell := 0, c0 := 0, s := 0, B := 0 } := by
    have hsup : primeDivisorSupport (7 * 19) = {7, 19} := by
      ext x; rw [mem_primeDivisorSupport_iff (by norm_num), Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun ⟨hx, hd⟩ => (hx.dvd_mul.mp hd).elim (fun h1 => Or.inl ((Nat.prime_dvd_prime_iff_eq hx hp7).mp h1)) (fun h2 => Or.inr ((Nat.prime_dvd_prime_iff_eq hx hp19).mp h2)),
        by rintro (rfl | rfl); exact ⟨hp7, dvd_mul_right 7 19⟩; exact ⟨hp19, dvd_mul_left 19 7⟩⟩
    have h719 : eDepthExec 7 19 = 0 := (eDepthExec_eq_iff_dvd hp7.pos hp19.two_le).mpr ⟨one_dvd _, fun hd => Nat.noConfusion (Nat.dvd_iff_mod_eq_zero.mp hd)⟩; have h197 : eDepthExec 19 7 = 0 := (eDepthExec_eq_iff_dvd hp19.pos hp7.two_le).mpr ⟨one_dvd _, fun hd => Nat.noConfusion (Nat.dvd_iff_mod_eq_zero.mp hd)⟩
    rw [show (133 : ℕ) = 7 * 19 by norm_num]; unfold indexedRSC5Of ExactSpecies.PrimeEX.DehydratingPrimeEx.primeSupportFinset; rw [hsup]; dsimp only
    simp only [Finset.sum_pair (by norm_num : (7 : ℕ) ≠ 19), eDepthExec_mul hp7.pos hp19.pos hp7, eDepthExec_mul hp7.pos hp19.pos hp19, h719, h197]; rfl
  have hinj := (typedFPSKRecord_injective (W := 30) (d := 7) (by norm_num)).1; have hm7 : ∀ {n : ℕ}, 7 ∣ n → ¬ 2 ∣ n → ¬ 3 ∣ n → ¬ 5 ∣ n → n.minFac = 7 := fun h7 h2 h3 h5 => minFac_eq_seven h7 h2 h3 h5
  refine ⟨(by simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true, not_false_eq_true]; exact ⟨⟨hinj.ne (by norm_num), hinj.ne (by norm_num), hinj.ne (by norm_num)⟩, ⟨hinj.ne (by norm_num), hinj.ne (by norm_num)⟩, hinj.ne (by norm_num)⟩),
    ⟨rfl, rfl, rfl, rfl⟩,
    ⟨rfl, rfl, (eDepthExec_eq_iff_dvd (by norm_num) (by norm_num)).mpr ⟨one_dvd _, fun h => Nat.noConfusion (Nat.dvd_iff_mod_eq_zero.mp h)⟩, (base_p_of_two_le (Nat.le_add_left 2 41)).trans hp43.minFac_eq, by unfold exactSpeciesOf; rw [show (43 : ℕ) = 43 ^ 1 by norm_num, indexedRSC5Of_prime_pow_local hp43 le_rfl]; rfl⟩,
    ⟨rfl, rfl, (eDepthExec_eq_iff_dvd (by norm_num) (by norm_num)).mpr ⟨⟨19, rfl⟩, fun h => Nat.noConfusion (Nat.dvd_iff_mod_eq_zero.mp h)⟩, (base_p_of_two_le (Nat.le_add_left 2 131)).trans (hm7 ⟨19, rfl⟩ (fun h => Nat.noConfusion (Nat.dvd_iff_mod_eq_zero.mp h)) (fun h => Nat.noConfusion (Nat.dvd_iff_mod_eq_zero.mp h)) (fun h => Nat.noConfusion (Nat.dvd_iff_mod_eq_zero.mp h))), by unfold exactSpeciesOf; rw [hi133]; rfl⟩,
    ⟨rfl, rfl, (eDepthExec_eq_iff_dvd (by norm_num) (by norm_num)).mpr ⟨⟨1, rfl⟩, fun h => Nat.noConfusion (Nat.dvd_iff_mod_eq_zero.mp h)⟩, (base_p_of_two_le (Nat.le_add_left 2 341)).trans (hm7 ⟨49, rfl⟩ (fun h => Nat.noConfusion (Nat.dvd_iff_mod_eq_zero.mp h)) (fun h => Nat.noConfusion (Nat.dvd_iff_mod_eq_zero.mp h)) (fun h => Nat.noConfusion (Nat.dvd_iff_mod_eq_zero.mp h))), by unfold exactSpeciesOf; rw [show (343 : ℕ) = 7 ^ 3 by norm_num, indexedRSC5Of_prime_pow_local hp7 (by norm_num)]; rfl⟩,
    ⟨rfl, rfl, (eDepthExec_eq_iff_dvd (by norm_num) (by norm_num)).mpr ⟨⟨1, rfl⟩, fun h => Nat.noConfusion (Nat.dvd_iff_mod_eq_zero.mp h)⟩, (base_p_of_two_le (Nat.le_add_left 2 47)).trans (hm7 ⟨7, rfl⟩ (fun h => Nat.noConfusion (Nat.dvd_iff_mod_eq_zero.mp h)) (fun h => Nat.noConfusion (Nat.dvd_iff_mod_eq_zero.mp h)) (fun h => Nat.noConfusion (Nat.dvd_iff_mod_eq_zero.mp h))), by unfold exactSpeciesOf; rw [show (49 : ℕ) = 7 ^ 2 by norm_num, indexedRSC5Of_prime_pow_local hp7 (by norm_num)]; rfl⟩⟩
private def norm25Pt : Fin 12 → GaussInt
  | 0 => ⟨-3, 4⟩ | 1 => ⟨3, 4⟩ | 2 => ⟨5, 0⟩ | 3 => ⟨-4, -3⟩ | 4 => ⟨-4, 3⟩ | 5 => ⟨0, 5⟩ | 6 => ⟨3, -4⟩ | 7 => ⟨-3, -4⟩ | 8 => ⟨-5, 0⟩ | 9 => ⟨4, 3⟩ | 10 => ⟨4, -3⟩ | _ => ⟨0, -5⟩
private def norm25Rec (k : Fin 12) : TypedGaussFPSKRecord := mkTypedGaussFPSKRecord (norm25Pt k) (match k with | 2 | 5 | 8 | 11 => 0 | _ => 2)
private def norm25Inv (r : TypedGaussFPSKRecord) : Fin 12 :=
  if r.re = -3 ∧ r.im = 4 then 0 else if r.re = 3 ∧ r.im = 4 then 1 else if r.re = 5 ∧ r.im = 0 then 2 else if r.re = -4 ∧ r.im = -3 then 3 else if r.re = -4 ∧ r.im = 3 then 4 else if r.re = 0 ∧ r.im = 5 then 5 else if r.re = 3 ∧ r.im = -4 then 6 else if r.re = -3 ∧ r.im = -4 then 7 else if r.re = -5 ∧ r.im = 0 then 8 else if r.re = 4 ∧ r.im = 3 then 9 else if r.re = 4 ∧ r.im = -3 then 10 else 11
private lemma norm25Inv_left (k : Fin 12) : norm25Inv (norm25Rec k) = k := by revert k; exact forall_fin12 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

/-- **Gaussian Norm-5 (`1+2i ≠ 2+i`) & All `12` Norm-25 Typed `FPSK` Separation (Wired to `24-M4` `D_4`):** -/
theorem gaussian_norm5_and_norm25_typedFPSK_separation :
    (∀ z₁ z₂ : GaussInt, ∀ d₁ d₂ : ℕ, mkTypedGaussFPSKRecord z₁ d₁ = mkTypedGaussFPSKRecord z₂ d₂ → z₁ = z₂ ∧ d₁ = d₂) ∧
    (gaussNormSq ⟨1, 2⟩ = 5 ∧ gaussNormSq ⟨2, 1⟩ = 5 ∧ mkTypedGaussFPSKRecord ⟨1, 2⟩ 1 ≠ mkTypedGaussFPSKRecord ⟨2, 1⟩ 1 ∧
      (mkTypedGaussFPSKRecord ⟨1, 2⟩ 1).chiralSign = -1 ∧ (mkTypedGaussFPSKRecord ⟨2, 1⟩ 1).chiralSign = 1) ∧
    (let units : List GaussInt := [1, gaussI, -1, -gaussI]
     let seeds : List (GaussInt × ℕ) := [(⟨1, 2⟩ ^ 2, 2), (⟨2, 1⟩ ^ 2, 2), (⟨2, 1⟩ * ⟨2, -1⟩, 0)]
     let recs := (units.flatMap fun u => seeds.map fun sd => mkTypedGaussFPSKRecord (u * sd.1) sd.2)
     recs.length = 12 ∧ recs.Nodup ∧ (∀ r ∈ recs, r.normSq = 25) ∧
     (∀ (k : ℕ) (z : GaussInt), gaussNormSq (ExactFlickerTheorem.Operations.OMC.SignedOMC5iBER_Arithmetic.unitCircleRotor k * z) = gaussNormSq z)) := by
  have hinj : ∀ z₁ z₂ : GaussInt, ∀ d₁ d₂ : ℕ, mkTypedGaussFPSKRecord z₁ d₁ = mkTypedGaussFPSKRecord z₂ d₂ → z₁ = z₂ ∧ d₁ = d₂ :=
    fun _ _ _ _ h => ⟨GaussInt.ext (congrArg TypedGaussFPSKRecord.re h) (congrArg TypedGaussFPSKRecord.im h), congrArg TypedGaussFPSKRecord.depth_g h⟩
  refine ⟨hinj, ⟨rfl, rfl, fun h => by have hr : (1 : ℤ) = 2 := congrArg TypedGaussFPSKRecord.re h; exact absurd hr (by norm_num), rfl, rfl⟩, ?_⟩
  dsimp only; have h12sq : (⟨1, 2⟩ : GaussInt) ^ 2 = ⟨-3, 4⟩ := (by rw [sq]; rfl); have h21sq : (⟨2, 1⟩ : GaussInt) ^ 2 = ⟨3, 4⟩ := (by rw [sq]; rfl); have hconj : (⟨2, 1⟩ : GaussInt) * ⟨2, -1⟩ = ⟨5, 0⟩ := rfl
  have hlist : ([1, gaussI, -1, -gaussI] : List GaussInt).flatMap (fun u => [(⟨1, 2⟩ ^ 2, 2), (⟨2, 1⟩ ^ 2, 2), (⟨2, 1⟩ * ⟨2, -1⟩, 0)].map fun sd => mkTypedGaussFPSKRecord (u * sd.1) sd.2) =
      (List.finRange 12).map norm25Rec := by rw [h12sq, h21sq, hconj]; rfl
  have hinj12 : Function.Injective norm25Rec := fun a b h => by have := congrArg norm25Inv h; rwa [norm25Inv_left a, norm25Inv_left b] at this
  have hns12 : ∀ k : Fin 12, (norm25Rec k).normSq = 25 := forall_fin12 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  rw [hlist]; refine ⟨by simp, (List.nodup_finRange 12).map hinj12, fun r hr => ?_, fun k z => (gauss_dihedral_d4_order_eight_relations k z).2.2.2.2.2.2.2.1⟩
  obtain ⟨k, _, rfl⟩ := List.mem_map.mp hr; exact hns12 k

/-- Bilateral index-reversal involution `revMat n` (`ρ_0` reflection on `Fin n`). -/
def revMat (n : ℕ) : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => if i.val + j.val + 1 = n then (1 : ℝ) else 0
/-- **`0`-Leakage `E_+ ⊕ E_-` Bilateral `ρ_0` Schur Block-Diagonalization (`V3-RH-01`):** -/
theorem bilateral_rho0_schur_ep_em_zero_leakage {n : ℕ}
    (M J : Matrix (Fin n) (Fin n) ℝ) (hMT : Mᵀ = M) (hJ2 : J * J = 1) (hJT : Jᵀ = J) (hJM : J * M = M * J) :
    ((revMat n)ᵀ = revMat n ∧ revMat n * revMat n = 1) ∧
    (∀ vp vm : Fin n → ℝ, J *ᵥ vp = vp → J *ᵥ vm = -vm → dotProduct vp (M *ᵥ vm) = 0 ∧ dotProduct vp vm = 0) ∧
    (∀ v : Fin n → ℝ, let vp := (1 / 2 : ℝ) • (v + J *ᵥ v); let vm := (1 / 2 : ℝ) • (v - J *ᵥ v)
      v = vp + vm ∧ J *ᵥ vp = vp ∧ J *ᵥ vm = -vm ∧ quadForm M v = quadForm M vp + quadForm M vm) ∧
    ((∀ v : Fin n → ℝ, v ≠ 0 → 0 < quadForm M v) ↔
      ((∀ vp : Fin n → ℝ, vp ≠ 0 → J *ᵥ vp = vp → 0 < quadForm M vp) ∧ (∀ vm : Fin n → ℝ, vm ≠ 0 → J *ᵥ vm = -vm → 0 < quadForm M vm))) := by
  have hrev2 : revMat n * revMat n = 1 := Matrix.ext fun i k => by
    simp only [Matrix.mul_apply, revMat, Matrix.of_apply, Matrix.one_apply]
    let j₀ : Fin n := ⟨n - 1 - i.val, Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.sub_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt) Nat.zero_lt_one)⟩
    have hj0_eq : i.val + j₀.val + 1 = n := by
      have h1 := Nat.sub_add_cancel (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt); have h2 := Nat.add_sub_of_le (Nat.le_sub_one_of_lt i.isLt); show i.val + (n - 1 - i.val) + 1 = n; linarith
    rw [Finset.sum_eq_single j₀]
    · have hif : (if i.val + j₀.val + 1 = n then (1 : ℝ) else 0) = 1 := by split_ifs; rfl
      rw [hif, one_mul]; by_cases hik : i = k
      · subst hik; rw [show (if j₀.val + i.val + 1 = n then (1 : ℝ) else 0) = 1 by (split_ifs with h; rfl; exact absurd (by linarith : j₀.val + i.val + 1 = n) h), show (if i = i then (1 : ℝ) else 0) = 1 by (split_ifs with h; rfl; exact absurd rfl h)]
      · rw [show (if j₀.val + k.val + 1 = n then (1 : ℝ) else 0) = 0 by (split_ifs with h; exact absurd (Fin.ext (by linarith)) hik; rfl), show (if i = k then (1 : ℝ) else 0) = 0 by (split_ifs; rfl)]
    · intro j _ hne; rw [show (if i.val + j.val + 1 = n then (1 : ℝ) else 0) = 0 by (split_ifs with h; exact absurd (Fin.ext (by linarith)) hne; rfl), zero_mul]
    · intro hnot; exact absurd (Finset.mem_univ j₀) hnot
  have hsch := commuting_involution_schur_block_diagonalization M J hMT hJ2 hJT hJM
  refine ⟨⟨Matrix.ext fun i j => by simp [revMat, add_comm i.val j.val], hrev2⟩,
    fun vp vm hp hm => ⟨(hsch.1 vp vm hp hm).2.2.1, (hsch.1 vp vm hp hm).2.2.2⟩, hsch.2,
    ⟨fun hpd => ⟨fun vp hne _ => hpd vp hne, fun vm hne _ => hpd vm hne⟩, fun ⟨hpp, hmm⟩ v hv => ?_⟩⟩
  obtain ⟨hsum, hJp, hJm, hquad⟩ := hsch.2 v; set vp := (1 / 2 : ℝ) • (v + J *ᵥ v); set vm := (1 / 2 : ℝ) • (v - J *ᵥ v); rw [hquad]
  by_cases hp0 : vp = 0
  · rw [hp0, show quadForm M (0 : Fin n → ℝ) = 0 by simp [quadForm], zero_add]; exact hmm vm (fun h => hv (by rw [hsum, hp0, h, add_zero])) hJm
  · by_cases hm0 : vm = 0
    · rw [hm0, show quadForm M (0 : Fin n → ℝ) = 0 by simp [quadForm], add_zero]; exact hpp vp hp0 hJp
    · exact add_pos (hpp vp hp0 hJp) (hmm vm hm0 hJm)
/-- Klein-4 group law on `Fin 4` isomorphic to `(ℤ/12ℤ)ˣ = {1, 5, 7, 11}`. -/
def v4Xor (a b : Fin 4) : Fin 4 := ⟨(a.val ^^^ b.val) % 4, Nat.mod_lt _ (Nat.succ_pos 3)⟩
private def v4HInt (α b : Fin 4) : ℤ := if ((α.val % 2) * (b.val / 2) + (α.val / 2) * (b.val % 2)) % 2 = 0 then 1 else -1
/-- Orthogonal Hadamard `V_4` character matrix (`χ_0, χ_4, χ_3, χ_12`) on `{1, 5, 7, 11}`. -/
def v4Hadamard (α b : Fin 4) : ℝ := if ((α.val % 2) * (b.val / 2) + (α.val / 2) * (b.val % 2)) % 2 = 0 then 1 else -1
/-- Commuting `V_4` regular-representation block convolution operator on `Fin 4 × Fin m`. -/
def v4ConvOp {m : ℕ} (M : Fin 4 → Matrix (Fin m) (Fin m) ℝ) : Matrix (Fin 4 × Fin m) (Fin 4 × Fin m) ℝ := Matrix.of fun p q => M (v4Xor p.1 q.1) p.2 q.2
/-- Exact `V_4` Schur isotypic channel projection `P_α` (`α : Fin 4`) on `Fin 4 × Fin m → ℝ`. -/
noncomputable def v4Proj {m : ℕ} (α : Fin 4) (v : Fin 4 × Fin m → ℝ) : Fin 4 × Fin m → ℝ := fun p => (1 / 4 : ℝ) * ∑ b : Fin 4, v4Hadamard α p.1 * v4Hadamard α b * v (b, p.2)

private lemma v4Hadamard_eq_intCast (α b : Fin 4) : v4Hadamard α b = (v4HInt α b : ℝ) := by unfold v4Hadamard v4HInt; rw [apply_ite (Int.cast (R := ℝ)), Int.cast_neg, Int.cast_one]
private lemma v4HInt_orth (α β : Fin 4) : v4HInt α 0 * v4HInt β 0 + v4HInt α 1 * v4HInt β 1 + v4HInt α 2 * v4HInt β 2 + v4HInt α 3 * v4HInt β 3 = if α = β then 4 else 0 := by revert α β; refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;> rfl
private lemma v4HInt_col_orth (a b : Fin 4) : v4HInt 0 a * v4HInt 0 b + v4HInt 1 a * v4HInt 1 b + v4HInt 2 a * v4HInt 2 b + v4HInt 3 a * v4HInt 3 b = if a = b then 4 else 0 := by revert a b; refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;> rfl
private lemma v4Xor_invol (a c : Fin 4) : v4Xor a (v4Xor a c) = c := by revert a c; refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;> rfl
private lemma v4HInt_sq (α a : Fin 4) : v4HInt α a * v4HInt α a = 1 := by revert α a; refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;> rfl
private lemma v4HInt_xor (α a g : Fin 4) : v4HInt α (v4Xor a g) = v4HInt α a * v4HInt α g := by revert α a g; refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;> rfl
private lemma v4Hadamard_orth (α β : Fin 4) : ∑ b : Fin 4, v4Hadamard α b * v4Hadamard β b = if α = β then 4 else 0 := by rw [Fin.sum_univ_four]; simp_rw [v4Hadamard_eq_intCast]; have h := congrArg (Int.cast (R := ℝ)) (v4HInt_orth α β); rw [apply_ite (Int.cast (R := ℝ))] at h; push_cast at h; exact h
private lemma v4Hadamard_col_orth (a b : Fin 4) : ∑ α : Fin 4, v4Hadamard α a * v4Hadamard α b = if a = b then 4 else 0 := by rw [Fin.sum_univ_four]; simp_rw [v4Hadamard_eq_intCast]; have h := congrArg (Int.cast (R := ℝ)) (v4HInt_col_orth a b); rw [apply_ite (Int.cast (R := ℝ))] at h; push_cast at h; exact h
private lemma v4Xor_comm (a b : Fin 4) : v4Xor a b = v4Xor b a := by revert a b; refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;> rfl
private lemma v4_conv_hadamard (α a : Fin 4) (f : Fin 4 → ℝ) : ∑ c : Fin 4, v4Hadamard α c * f (v4Xor a c) = v4Hadamard α a * ∑ g : Fin 4, v4Hadamard α g * f g := by
  rw [Finset.mul_sum]; refine Fintype.sum_equiv ⟨v4Xor a, v4Xor a, v4Xor_invol a, v4Xor_invol a⟩ _ _ fun c => ?_
  simp only [Equiv.coe_fn_mk, v4Hadamard_eq_intCast]
  rw [show v4HInt α c = v4HInt α a * v4HInt α (v4Xor a c) by rw [v4HInt_xor, ← mul_assoc, v4HInt_sq, one_mul]]; push_cast; rw [mul_assoc]

private lemma v4_conv_comm_step {m : ℕ} (F : Fin 4 → Fin m → Fin m → ℝ) (w : Fin 4 × Fin m → ℝ) (α a : Fin 4) (i : Fin m) :
    ∑ c : Fin 4, ∑ j : Fin m, F (v4Xor a c) i j * ((1 / 4 : ℝ) * ∑ b : Fin 4, v4Hadamard α c * v4Hadamard α b * w (b, j)) =
    (1 / 4 : ℝ) * ∑ b : Fin 4, v4Hadamard α a * v4Hadamard α b * ∑ c : Fin 4, ∑ j : Fin m, F (v4Xor b c) i j * w (c, j) := by
  calc ∑ c : Fin 4, ∑ j : Fin m, F (v4Xor a c) i j * ((1 / 4 : ℝ) * ∑ b : Fin 4, v4Hadamard α c * v4Hadamard α b * w (b, j))
      = ∑ j : Fin m, ∑ b : Fin 4, (1 / 4 : ℝ) * v4Hadamard α b * w (b, j) * (∑ c : Fin 4, v4Hadamard α c * F (v4Xor a c) i j) := by simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ => by rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => by ring
    _ = ∑ j : Fin m, ∑ b : Fin 4, (1 / 4 : ℝ) * v4Hadamard α a * w (b, j) * (∑ c : Fin 4, v4Hadamard α c * F (v4Xor c b) i j) := by refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun b _ => ?_; simp_rw [fun c => v4Xor_comm c b]; rw [v4_conv_hadamard α a (fun g => F g i j), v4_conv_hadamard α b (fun g => F g i j)]; ring
    _ = (1 / 4 : ℝ) * ∑ b : Fin 4, v4Hadamard α a * v4Hadamard α b * ∑ c : Fin 4, ∑ j : Fin m, F (v4Xor b c) i j * w (c, j) := by simp_rw [Finset.mul_sum]; rw [Finset.sum_congr rfl fun _ _ => Finset.sum_comm, Finset.sum_comm]; refine Finset.sum_congr rfl fun c _ => ?_; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun j _ => by ring
private lemma v4_conv_quad_step {m : ℕ} (F : Fin 4 → Fin m → Fin m → ℝ) (x : Fin m → ℝ) (α : Fin 4) :
    ∑ a : Fin 4, ∑ i : Fin m, (v4Hadamard α a * x i) * ∑ b : Fin 4, ∑ j : Fin m, F (v4Xor a b) i j * (v4Hadamard α b * x j) =
    4 * ∑ i : Fin m, x i * ∑ j : Fin m, (∑ g : Fin 4, v4Hadamard α g * F g i j) * x j := by
  calc ∑ a : Fin 4, ∑ i : Fin m, (v4Hadamard α a * x i) * ∑ b : Fin 4, ∑ j : Fin m, F (v4Xor a b) i j * (v4Hadamard α b * x j)
      = ∑ i : Fin m, ∑ j : Fin m, ∑ a : Fin 4, v4Hadamard α a * x i * x j * (∑ b : Fin 4, v4Hadamard α b * F (v4Xor a b) i j) := by simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ => ?_; rw [Finset.sum_congr rfl fun _ _ => Finset.sum_comm, Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    _ = ∑ i : Fin m, ∑ j : Fin m, (∑ a : Fin 4, v4Hadamard α a * v4Hadamard α a) * (x i * ((∑ g : Fin 4, v4Hadamard α g * F g i j) * x j)) := by refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_; simp_rw [fun a => v4_conv_hadamard α a (fun g => F g i j)]; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun a _ => by ring
    _ = 4 * ∑ i : Fin m, x i * ∑ j : Fin m, (∑ g : Fin 4, v4Hadamard α g * F g i j) * x j := by simp only [v4Hadamard_orth, ↓reduceIte, Finset.mul_sum]

/-- **`4`-Channel Mod-12 `V_4` Schur Projections (`0` Off-Diagonal Character Leakage):** -/
theorem mod12_v4_four_channel_schur_projections {m : ℕ} (M : Fin 4 → Matrix (Fin m) (Fin m) ℝ) :
    (v4Hadamard 1 0 = (chi4Int 1 : ℝ) ∧ v4Hadamard 1 1 = (chi4Int 5 : ℝ) ∧ v4Hadamard 1 2 = (chi4Int 7 : ℝ) ∧ v4Hadamard 1 3 = (chi4Int 11 : ℝ)) ∧
    (∀ v : Fin 4 × Fin m → ℝ, (∑ α : Fin 4, v4Proj α v) = v) ∧
    (∀ α β : Fin 4, ∀ v : Fin 4 × Fin m → ℝ, v4Proj α (v4Proj β v) = if α = β then v4Proj α v else 0) ∧
    (∀ α β : Fin 4, α ≠ β → ∀ u w : Fin 4 × Fin m → ℝ, dotProduct (v4Proj α u) (v4Proj β w) = 0 ∧ dotProduct (v4Proj α u) ((v4ConvOp M) *ᵥ (v4Proj β w)) = 0) ∧
    (∀ v : Fin 4 × Fin m → ℝ, dotProduct v ((v4ConvOp M) *ᵥ v) = ∑ α : Fin 4, dotProduct (v4Proj α v) ((v4ConvOp M) *ᵥ (v4Proj α v))) ∧
    (∀ α : Fin 4, ∀ x : Fin m → ℝ, dotProduct (fun p : Fin 4 × Fin m => v4Hadamard α p.1 * x p.2) ((v4ConvOp M) *ᵥ (fun p : Fin 4 × Fin m => v4Hadamard α p.1 * x p.2)) = 4 * quadForm (∑ g : Fin 4, v4Hadamard α g • M g) x) := by
  have hsum_proj : ∀ v : Fin 4 × Fin m → ℝ, (∑ α : Fin 4, v4Proj α v) = v := fun v => by
    funext ⟨a, i⟩; simp only [Finset.sum_apply, v4Proj]
    calc ∑ α : Fin 4, (1 / 4 : ℝ) * ∑ b : Fin 4, v4Hadamard α a * v4Hadamard α b * v (b, i)
        = (1 / 4 : ℝ) * ∑ b : Fin 4, (∑ α : Fin 4, v4Hadamard α a * v4Hadamard α b) * v (b, i) := by simp_rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
      _ = (1 / 4 : ℝ) * ∑ b : Fin 4, (if a = b then (4 : ℝ) else 0) * v (b, i) := by simp_rw [v4Hadamard_col_orth]
      _ = v (a, i) := by rw [Finset.sum_eq_single a]; { simp only [↓reduceIte]; ring }; { intro b _ hba; rw [show (if a = b then (4 : ℝ) else 0) = 0 by (split_ifs with h; exact absurd h.symm hba; rfl), zero_mul] }; { intro hnot; exact absurd (Finset.mem_univ a) hnot }
  have hidem : ∀ α β : Fin 4, ∀ v : Fin 4 × Fin m → ℝ, v4Proj α (v4Proj β v) = if α = β then v4Proj α v else 0 := fun α β v => by
    funext ⟨a, i⟩
    have hcalc : (1 / 4 : ℝ) * ∑ b : Fin 4, v4Hadamard α a * v4Hadamard α b * ((1 / 4 : ℝ) * ∑ c : Fin 4, v4Hadamard β b * v4Hadamard β c * v (c, i)) =
        (1 / 16 : ℝ) * v4Hadamard α a * ∑ c : Fin 4, (∑ b : Fin 4, v4Hadamard α b * v4Hadamard β b) * v4Hadamard β c * v (c, i) := by
      simp_rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun b _ => by ring
    by_cases hab : α = β
    · subst hab; simp only [ite_true]; unfold v4Proj; rw [hcalc]; simp_rw [v4Hadamard_orth]; simp only [↓reduceIte, Finset.mul_sum]; exact Finset.sum_congr rfl fun c _ => by ring
    · simp only [hab, ite_false, Pi.zero_apply]; unfold v4Proj; rw [hcalc]; simp_rw [v4Hadamard_orth]; simp only [hab, ↓reduceIte, zero_mul, Finset.sum_const_zero, mul_zero]
  have hcomm_proj : ∀ α : Fin 4, ∀ w : Fin 4 × Fin m → ℝ, (v4ConvOp M) *ᵥ (v4Proj α w) = v4Proj α ((v4ConvOp M) *ᵥ w) := fun α w => by
    funext ⟨a, i⟩; simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, v4ConvOp, Matrix.of_apply, v4Proj]; exact v4_conv_comm_step (fun g i j => M g i j) w α a i
  have hdot : ∀ α β : Fin 4, α ≠ β → ∀ u y : Fin 4 × Fin m → ℝ, dotProduct (v4Proj α u) (v4Proj β y) = 0 := fun α β hne u y => by
    simp only [dotProduct, Fintype.sum_prod_type, v4Proj]
    calc ∑ a : Fin 4, ∑ i : Fin m, ((1 / 4 : ℝ) * ∑ b : Fin 4, v4Hadamard α a * v4Hadamard α b * u (b, i)) * ((1 / 4 : ℝ) * ∑ b' : Fin 4, v4Hadamard β a * v4Hadamard β b' * y (b', i))
        = ∑ i : Fin m, (∑ a : Fin 4, v4Hadamard α a * v4Hadamard β a) * (((1 / 4 : ℝ) * ∑ b : Fin 4, v4Hadamard α b * u (b, i)) * ((1 / 4 : ℝ) * ∑ b' : Fin 4, v4Hadamard β b' * y (b', i))) := by
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ => ?_; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ => ?_
            rw [show (∑ b : Fin 4, v4Hadamard α a * v4Hadamard α b * u (b, i)) = v4Hadamard α a * ∑ b : Fin 4, v4Hadamard α b * u (b, i) by simp_rw [mul_assoc]; rw [← Finset.mul_sum],
              show (∑ b' : Fin 4, v4Hadamard β a * v4Hadamard β b' * y (b', i)) = v4Hadamard β a * ∑ b' : Fin 4, v4Hadamard β b' * y (b', i) by simp_rw [mul_assoc]; rw [← Finset.mul_sum]]; ring
      _ = 0 := by simp only [v4Hadamard_orth, hne, ↓reduceIte, zero_mul, Finset.sum_const_zero]
  refine ⟨⟨by rw [v4Hadamard_eq_intCast, show v4HInt 1 0 = 1 from rfl]; norm_num [chi4Int],
    by rw [v4Hadamard_eq_intCast, show v4HInt 1 1 = 1 from rfl]; norm_num [chi4Int],
    by rw [v4Hadamard_eq_intCast, show v4HInt 1 2 = -1 from rfl]; norm_num [chi4Int],
    by rw [v4Hadamard_eq_intCast, show v4HInt 1 3 = -1 from rfl]; norm_num [chi4Int]⟩,
    hsum_proj, hidem, fun α β hne u w => ⟨hdot α β hne u w, by rw [hcomm_proj]; exact hdot α β hne u _⟩, fun v => ?_, fun α x => ?_⟩
  · (conv_lhs => rw [← hsum_proj v]); rw [Matrix.mulVec_sum, sum_dotProduct]; refine Finset.sum_congr rfl fun α _ => ?_
    rw [dotProduct_sum, Finset.sum_eq_single α]; { intro β _ hba; rw [hcomm_proj]; exact hdot α β (Ne.symm hba) v _ }; { intro hnot; exact absurd (Finset.mem_univ α) hnot }
  · simp only [quadForm, dotProduct, Matrix.mulVec, Fintype.sum_prod_type, v4ConvOp, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    exact v4_conv_quad_step (fun g i j => M g i j) x α

-- SECTION 2: `V3-RH-02` QUADRATIC-FORM CONTRACTION & `#026` STRATA

/-- **Two-Sided Whitened Contraction Directly on Quadratic Forms (`0 D_+^{-1/2}`, `V3-RH-02`):** -/
theorem whitened_contraction_quadForm_iff {n : ℕ} (D_plus R_plus : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) (hD : 0 < quadForm D_plus x) :
    ((0 < quadForm (D_plus + R_plus) x ∧ quadForm (D_plus + R_plus) x < 2 * quadForm D_plus x) ↔ |quadForm R_plus x| < quadForm D_plus x) ∧
    (|quadForm R_plus x| < quadForm D_plus x ↔ |quadForm R_plus x / quadForm D_plus x| < 1) := by
  have hadd := (whitened_dc_ac_psd_of_rayleigh_ge_neg_one D_plus R_plus x hD).1
  have hdiv : |quadForm R_plus x / quadForm D_plus x| < 1 ↔ |quadForm R_plus x| < quadForm D_plus x := by rw [abs_div, abs_of_pos hD, div_lt_one hD]
  rw [hadd]; exact ⟨by rw [abs_lt]; exact ⟨fun ⟨hlo, hhi⟩ => ⟨by linarith, by linarith⟩, fun ⟨hlo, hhi⟩ => ⟨by linarith, by linarith⟩⟩, hdiv.symm⟩
/-- **`R35-GUARD-W1-02` Explicit Non-Circular Contraction & Adaptive Metric `D_+` Positivity:** -/
theorem r35_guard_w1_02_noncircular_and_adaptive_metric {n : ℕ}
    (W_full G₀ W_pole Γ_sq : Matrix (Fin n) (Fin n) ℝ) (c_FK : ℝ) (x : Fin n → ℝ)
    (hc : 0 < c_FK) (hG0 : 0 < quadForm G₀ x) (hWp : 0 ≤ quadForm W_pole x) (hGs : 0 ≤ quadForm Γ_sq x) :
    let D_plus := c_FK • G₀ + W_pole + (1 / 2 : ℝ) • Γ_sq; let R_plus := W_full - D_plus
    0 < quadForm D_plus x ∧ (-(quadForm D_plus x) < quadForm R_plus x ↔ 0 < quadForm W_full x) ∧
    (0 < quadForm W_full x → quadForm W_full x < 2 * quadForm D_plus x → |quadForm R_plus x| < quadForm D_plus x ∧ |quadForm R_plus x / quadForm D_plus x| < 1) := by
  dsimp only; set D_plus := c_FK • G₀ + W_pole + (1 / 2 : ℝ) • Γ_sq; set R_plus := W_full - D_plus
  have hD_pos : 0 < quadForm D_plus x := by
    rw [show quadForm D_plus x = c_FK * quadForm G₀ x + quadForm W_pole x + (1 / 2 : ℝ) * quadForm Γ_sq x by
      simp only [quadForm, D_plus, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]]; nlinarith
  have hR_eq : quadForm R_plus x = quadForm W_full x - quadForm D_plus x := by simp only [quadForm, R_plus, Matrix.sub_mulVec, dotProduct_sub]
  have hW_split : quadForm (D_plus + R_plus) x = quadForm W_full x := by rw [show D_plus + R_plus = W_full by dsimp only [R_plus]; exact add_sub_cancel D_plus W_full]
  refine ⟨hD_pos, by rw [hR_eq]; exact ⟨fun h => by linarith, fun h => by linarith⟩, fun hW_pos hW_lt => ?_⟩
  have hwc := (whitened_contraction_quadForm_iff D_plus R_plus x hD_pos).1.mp (hW_split ▸ ⟨hW_pos, hW_lt⟩)
  exact ⟨hwc, (whitened_contraction_quadForm_iff D_plus R_plus x hD_pos).2.mp hwc⟩
/-- **Congruence Invariance of Two-Sided Whitened Contraction (`R34-GUARD-08` × `V3-RH-02`):** -/
theorem congruence_preserves_whitened_contraction {n : ℕ} (D W T U : Matrix (Fin n) (Fin n) ℝ) (hUT : U * T = 1) (hTU : T * U = 1) :
    (∀ x : Fin n → ℝ, x ≠ 0 → 0 < quadForm D x ∧ 0 < quadForm W x ∧ quadForm W x < 2 * quadForm D x) ↔
    (∀ y : Fin n → ℝ, y ≠ 0 → 0 < quadForm (T * D * Tᵀ) y ∧ 0 < quadForm (T * W * Tᵀ) y ∧ quadForm (T * W * Tᵀ) y < 2 * quadForm (T * D * Tᵀ) y) := by
  have hc := congruence_preserves_posDef_and_rayleigh_spectrum T U hUT hTU
  have hT_U : Tᵀ * Uᵀ = 1 := by rw [← Matrix.transpose_mul, hUT, Matrix.transpose_one]
  have hU_T : Uᵀ * Tᵀ = 1 := by rw [← Matrix.transpose_mul, hTU, Matrix.transpose_one]
  have hsurj : ∀ w : Fin n → ℝ, Tᵀ *ᵥ (Uᵀ *ᵥ w) = w := fun w => by rw [Matrix.mulVec_mulVec, hT_U, Matrix.one_mulVec]
  have hne : ∀ v : Fin n → ℝ, Tᵀ *ᵥ v ≠ 0 ↔ v ≠ 0 := fun v => ⟨fun h hv => h (by rw [hv, Matrix.mulVec_zero]),
    fun hv h0 => hv (by have := congrArg (Uᵀ *ᵥ ·) h0; rwa [Matrix.mulVec_mulVec, hU_T, Matrix.one_mulVec, Matrix.mulVec_zero] at this)⟩
  refine ⟨fun h y hy => by rw [hc.1 D y, hc.1 W y]; exact h (Tᵀ *ᵥ y) ((hne y).mpr hy), fun h x hx => ?_⟩
  have h1 := h (Uᵀ *ᵥ x) ((hne _).mp (by rw [hsurj]; exact hx)); rwa [hc.1 D (Uᵀ *ᵥ x), hc.1 W (Uᵀ *ᵥ x), hsurj] at h1
/-- `#026` Square-Cutoff LPF Stratum `S_2`: `X < d^3` (`100%` `Ω = 2`). -/
def stratumS2 (X : ℕ) (S : Finset ℕ) : Finset ℕ := S.filter (fun n => X < n.minFac ^ 3)
/-- `#026` Square-Cutoff LPF Stratum `S_{23}`: `d^3 ≤ X < d^4` (`Ω ∈ {2, 3}`, `0` `P-4+`). -/
def stratumS23 (X : ℕ) (S : Finset ℕ) : Finset ℕ := S.filter (fun n => n.minFac ^ 3 ≤ X ∧ X < n.minFac ^ 4)
/-- `#026` Square-Cutoff LPF Stratum `S_low`: `d^4 ≤ X`. -/
def stratumSlow (X : ℕ) (S : Finset ℕ) : Finset ℕ := S.filter (fun n => n.minFac ^ 4 ≤ X)

private lemma bigOmega_prime_mul {p m : ℕ} (hp : Nat.Prime p) (hm : 1 ≤ m) : bigOmega (p * m) = 1 + bigOmega m := by
  unfold bigOmega; have hpm : 1 ≤ p * m := Nat.mul_pos hp.pos hm; have h1 : eDepthExec p p = 1 := by simpa using eDepthExec_prime_pow_local (e := 1) hp
  have h0 : ∀ q : ℕ, Nat.Prime q → q ≠ p → eDepthExec p q = 0 := fun q hq hqp =>
    (eDepthExec_eq_iff_dvd hp.pos hq.two_le).mpr ⟨one_dvd p, fun hd => hqp ((Nat.prime_dvd_prime_iff_eq hq hp).mp (by simpa using hd))⟩
  by_cases hpm_dvd : p ∣ m
  · have hsup : primeDivisorSupport (p * m) = primeDivisorSupport m := by ext q; simp only [mem_primeDivisorSupport_iff hpm, mem_primeDivisorSupport_iff hm]; exact ⟨fun ⟨hq, hd⟩ => ⟨hq, (hq.dvd_mul.mp hd).elim (fun hqp => (Nat.prime_dvd_prime_iff_eq hq hp).mp hqp ▸ hpm_dvd) id⟩, fun ⟨hq, hd⟩ => ⟨hq, dvd_mul_of_dvd_right hd p⟩⟩
    have hp_mem : p ∈ primeDivisorSupport m := (mem_primeDivisorSupport_iff hm).mpr ⟨hp, hpm_dvd⟩
    rw [hsup, ← Finset.add_sum_erase _ _ hp_mem, ← Finset.add_sum_erase (primeDivisorSupport m) _ hp_mem, eDepthExec_mul hp.pos hm hp, h1, Finset.sum_congr rfl fun q hq => by obtain ⟨hne, hqm⟩ := Finset.mem_erase.mp hq; have hq_pr := ((mem_primeDivisorSupport_iff hm).mp hqm).1; rw [eDepthExec_mul hp.pos hm hq_pr, h0 q hq_pr hne, zero_add]]; ring
  · have hsup : primeDivisorSupport (p * m) = insert p (primeDivisorSupport m) := by ext q; simp only [mem_primeDivisorSupport_iff hpm, Finset.mem_insert, mem_primeDivisorSupport_iff hm]; exact ⟨fun ⟨hq, hd⟩ => (hq.dvd_mul.mp hd).elim (fun hqp => Or.inl ((Nat.prime_dvd_prime_iff_eq hq hp).mp hqp)) (fun hqm => Or.inr ⟨hq, hqm⟩), by rintro (rfl | ⟨hq, hqm⟩); exact ⟨hp, dvd_mul_right _ m⟩; exact ⟨hq, dvd_mul_of_dvd_right hqm p⟩⟩
    have hp_not : p ∉ primeDivisorSupport m := fun h => hpm_dvd ((mem_primeDivisorSupport_iff hm).mp h).2
    rw [hsup, Finset.sum_insert hp_not, eDepthExec_mul hp.pos hm hp, h1, (eDepthExec_eq_iff_dvd (e := 0) hm hp.two_le).mpr ⟨one_dvd m, fun hd => hpm_dvd (by simpa using hd)⟩, add_zero, Finset.sum_congr rfl fun q hq => by have hq_pr := ((mem_primeDivisorSupport_iff hm).mp hq).1; rw [eDepthExec_mul hp.pos hm hq_pr, h0 q hq_pr (fun heq => hp_not (heq ▸ hq)), zero_add]]

/-- **`#026` Stratum Conservation `S = S_2 ⊔ S_{23} ⊔ S_low` & Exact `bigOmega` Locks:** -/
theorem stratum026_conservation_and_lpf_bounds (X : ℕ) (S : Finset ℕ) (F : ℕ → ℝ) :
    Disjoint (stratumS2 X S) (stratumS23 X S) ∧ Disjoint (stratumS2 X S) (stratumSlow X S) ∧
    Disjoint (stratumS23 X S) (stratumSlow X S) ∧ stratumS2 X S ∪ stratumS23 X S ∪ stratumSlow X S = S ∧
    S.card = (stratumS2 X S).card + (stratumS23 X S).card + (stratumSlow X S).card ∧
    ∑ n ∈ S, F n = ∑ n ∈ stratumS2 X S, F n + ∑ n ∈ stratumS23 X S, F n + ∑ n ∈ stratumSlow X S, F n ∧
    (∀ n ∈ S, 2 ≤ n → ¬ Nat.Prime n → n ≤ X → (n ∈ stratumS2 X S → bigOmega n = 2) ∧ (n ∈ stratumS23 X S → bigOmega n = 2 ∨ bigOmega n = 3)) := by
  have hd12 : Disjoint (stratumS2 X S) (stratumS23 X S) := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by linarith [h1, h2.1]
  have hd13 : Disjoint (stratumS2 X S) (stratumSlow X S) := Finset.disjoint_filter.mpr fun n _ h1 h3 => by linarith [Nat.pow_le_pow_right (Nat.minFac_pos n) (by norm_num : 3 ≤ 4), h1, h3]
  have hd23 : Disjoint (stratumS23 X S) (stratumSlow X S) := Finset.disjoint_filter.mpr fun _ _ h2 h3 => by linarith [h2.2, h3]
  have hd12_3 := Finset.disjoint_union_left.mpr ⟨hd13, hd23⟩
  have huni : stratumS2 X S ∪ stratumS23 X S ∪ stratumSlow X S = S := by
    ext n; simp only [stratumS2, stratumS23, stratumSlow, Finset.mem_union, Finset.mem_filter]
    refine ⟨fun h => h.elim (fun h12 => h12.elim And.left And.left) And.left, fun hn => ?_⟩
    rcases lt_or_ge X (n.minFac ^ 3) with h1 | h1; · exact Or.inl (Or.inl ⟨hn, h1⟩)
    rcases lt_or_ge X (n.minFac ^ 4) with h2 | h2; · exact Or.inl (Or.inr ⟨hn, h1, h2⟩)
    exact Or.inr ⟨hn, h2⟩
  refine ⟨hd12, hd13, hd23, huni, (by (conv_lhs => rw [← huni]); rw [Finset.card_union_of_disjoint hd12_3, Finset.card_union_of_disjoint hd12]),
    (by (conv_lhs => rw [← huni]); rw [Finset.sum_union hd12_3, Finset.sum_union hd12]), fun n _ hn2 hnp hnX => ?_⟩
  set d := n.minFac; set m := n / d; have hd_pr := Nat.minFac_prime (by linarith : n ≠ 1); have hdm : d * m = n := Nat.mul_div_cancel' (Nat.minFac_dvd n)
  have hge2 : ∀ {k a b : ℕ}, 2 ≤ k → 2 ≤ a → Nat.Prime a → a * b = k → ¬ Nat.Prime k → 2 ≤ b := fun hk ha hpa hab hnk => by
    by_contra hlt; rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ (Nat.lt_of_not_ge hlt)) with h1 | h0
    · rw [h1, mul_one] at hab; rw [← hab] at hnk; exact hnk hpa
    · rw [Nat.lt_one_iff.mp h0, mul_zero] at hab; linarith
  have hm2 : 2 ≤ m := hge2 hn2 hd_pr.two_le hd_pr hdm hnp; have hd_le_m : d ≤ m.minFac := Nat.minFac_le_of_dvd (Nat.minFac_prime (by linarith)).two_le (dvd_trans (Nat.minFac_dvd m) ⟨d, by rw [← hdm, mul_comm]⟩)
  have hbo1 : ∀ p : ℕ, Nat.Prime p → bigOmega p = 1 := fun p hp => by have h0 : bigOmega 1 = 0 := (by unfold bigOmega; rw [Finset.eq_empty_iff_forall_notMem.mpr fun q hq => let ⟨hpq, hdq⟩ := (mem_primeDivisorSupport_iff le_rfl).mp hq; hpq.ne_one (Nat.dvd_one.mp hdq), Finset.sum_empty]); simpa [h0] using bigOmega_prime_mul hp le_rfl
  refine ⟨fun hs2 => ?_, fun hs23 => ?_⟩
  · have hX : X < d ^ 3 := (Finset.mem_filter.mp hs2).2; have hm_pr : Nat.Prime m := by (by_contra hnp'; have hd3 : d ^ 3 ≤ n := (by rw [← hdm, pow_succ']; exact Nat.mul_le_mul_left d (le_trans (Nat.pow_le_pow_left hd_le_m 2) (Nat.minFac_sq_le_self (by linarith) hnp'))); linarith)
    rw [← hdm, bigOmega_prime_mul hd_pr (by linarith), hbo1 m hm_pr]
  · have hX : X < d ^ 4 := (Finset.mem_filter.mp hs23).2.2; by_cases hm_pr : Nat.Prime m; · exact Or.inl (by rw [← hdm, bigOmega_prime_mul hd_pr (by linarith), hbo1 m hm_pr])
    right; set p₂ := m.minFac; set m₂ := m / p₂; have hp2_pr := Nat.minFac_prime (by linarith : m ≠ 1); have hp2m2 : p₂ * m₂ = m := Nat.mul_div_cancel' (Nat.minFac_dvd m)
    have hm2_ge2 : 2 ≤ m₂ := hge2 hm2 hp2_pr.two_le hp2_pr hp2m2 hm_pr; have hd_le_m2 : d ≤ m₂.minFac := Nat.minFac_le_of_dvd (Nat.minFac_prime (by linarith)).two_le (dvd_trans (Nat.minFac_dvd m₂) (dvd_trans (⟨p₂, by rw [← hp2m2, mul_comm]⟩ : m₂ ∣ m) ⟨d, by rw [← hdm, mul_comm]⟩))
    have hm2_pr : Nat.Prime m₂ := by (by_contra hnp2; have hd4 : d ^ 4 ≤ n := (by rw [show d ^ 4 = (d * d) * d ^ 2 by ring, ← hdm, ← hp2m2, ← mul_assoc]; exact Nat.mul_le_mul (Nat.mul_le_mul_left d hd_le_m) (le_trans (Nat.pow_le_pow_left hd_le_m2 2) (Nat.minFac_sq_le_self (by linarith) hnp2))); linarith)
    rw [← hdm, ← hp2m2, bigOmega_prime_mul hd_pr (by linarith), bigOmega_prime_mul hp2_pr (by linarith), hbo1 m₂ hm2_pr]

-- SECTION 3: ANALYTIC NEWTONIAN FLICKER ATOM EULER WELD (`14A-M1` × `15-M4`)

/-- Newtonian Flicker Atom `ln p / (p^s - 1)`. -/
noncomputable def newtonianFlickerAtom (p : ℕ) (s : ℂ) : ℂ := ((Real.log (p : ℝ) : ℝ) : ℂ) / ((p : ℂ) ^ s - 1)
/-- Primary prime mode `ln p / p^s`. -/
noncomputable def newtonianPrimeMode (p : ℕ) (s : ℂ) : ℂ := ((Real.log (p : ℝ) : ℝ) : ℂ) / (p : ℂ) ^ s
/-- Higher-power Newtonian tail atom `ln p / (p^s (p^s - 1))`. -/
noncomputable def newtonianTailAtom (p : ℕ) (s : ℂ) : ℂ := ((Real.log (p : ℝ) : ℝ) : ℂ) / ((p : ℂ) ^ s * ((p : ℂ) ^ s - 1))
/-- **Newtonian Flicker Atom Split, Convergent Geometric Euler Expansion & Tail Bound:** -/
theorem newtonianFlickerAtom_cpow_split_and_series {p : ℕ} (hp : 2 ≤ p) {s : ℂ} (hs : 0 < s.re) :
    1 < ‖(p : ℂ) ^ s‖ ∧ ‖(p : ℂ) ^ (-s)‖ < 1 ∧ (p : ℂ) ^ s ≠ 0 ∧ (p : ℂ) ^ s ≠ 1 ∧
    newtonianFlickerAtom p s = newtonianPrimeMode p s + newtonianTailAtom p s ∧
    (Summable (fun k : ℕ => ((Real.log (p : ℝ) : ℝ) : ℂ) / (p : ℂ) ^ (((k + 1 : ℕ) : ℂ) * s)) ∧
      ∑' k : ℕ, ((Real.log (p : ℝ) : ℝ) : ℂ) / (p : ℂ) ^ (((k + 1 : ℕ) : ℂ) * s) = newtonianFlickerAtom p s) ∧
    (Summable (fun m : ℕ => ((Real.log (p : ℝ) : ℝ) : ℂ) / (p : ℂ) ^ (((m + 2 : ℕ) : ℂ) * s)) ∧
      ∑' m : ℕ, ((Real.log (p : ℝ) : ℝ) : ℂ) / (p : ℂ) ^ (((m + 2 : ℕ) : ℂ) * s) = newtonianTailAtom p s) ∧
    ‖newtonianFlickerAtom p s - newtonianPrimeMode p s‖ ≤ Real.log (p : ℝ) / (‖(p : ℂ) ^ s‖ * (‖(p : ℂ) ^ s‖ - 1)) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by linarith : 0 < p)
  have hp_c0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by linarith); have hlog_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast (by linarith : 1 < p))
  have hnorm_ps : ‖(p : ℂ) ^ s‖ = Real.exp (Real.log (p : ℝ) * s.re) := by rw [Complex.cpow_def_of_ne_zero hp_c0, show Complex.log (p : ℂ) = ((Real.log (p : ℝ) : ℝ) : ℂ) by rw [← Complex.ofReal_natCast, Complex.ofReal_log hp_pos.le], Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have h_gt1 : 1 < ‖(p : ℂ) ^ s‖ := hnorm_ps ▸ Real.one_lt_exp_iff.mpr (mul_pos hlog_pos hs); have hps_ne0 : (p : ℂ) ^ s ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hp_c0)
  have hps_ne1 : (p : ℂ) ^ s ≠ 1 := fun h => (by rw [h, norm_one] at h_gt1; exact lt_irrefl 1 h_gt1); have hps_sub1_ne0 : (p : ℂ) ^ s - 1 ≠ 0 := sub_ne_zero.mpr hps_ne1
  have hsplit : newtonianFlickerAtom p s = newtonianPrimeMode p s + newtonianTailAtom p s := (by unfold newtonianFlickerAtom newtonianPrimeMode newtonianTailAtom; field_simp [hps_ne0, hps_sub1_ne0]; ring)
  set z : ℂ := (p : ℂ) ^ (-s); have hz_eq : z = ((p : ℂ) ^ s)⁻¹ := Complex.cpow_neg (p : ℂ) s; have hz_norm : ‖z‖ < 1 := (by rw [hz_eq, norm_inv]; exact inv_lt_one_of_one_lt₀ h_gt1)
  have hz_pow : ∀ n : ℕ, z ^ n = ((p : ℂ) ^ ((n : ℂ) * s))⁻¹ := fun n => by dsimp only [z]; rw [← Complex.cpow_nat_mul, show (n : ℂ) * (-s) = -((n : ℂ) * s) by ring, Complex.cpow_neg]
  have hgeom := hasSum_geometric_of_norm_lt_one hz_norm
  have hhas1 : HasSum (fun k : ℕ => ((Real.log (p : ℝ) : ℝ) : ℂ) / (p : ℂ) ^ (((k + 1 : ℕ) : ℂ) * s)) (newtonianFlickerAtom p s) := by
    have hmul : HasSum (fun k : ℕ => ((Real.log (p : ℝ) : ℝ) : ℂ) / (p : ℂ) ^ (((k + 1 : ℕ) : ℂ) * s)) (((Real.log (p : ℝ) : ℝ) : ℂ) * z * (1 - z)⁻¹) := (hgeom.mul_left (((Real.log (p : ℝ) : ℝ) : ℂ) * z)).congr_fun fun k => by rw [mul_assoc, ← pow_succ', hz_pow (k + 1), div_eq_mul_inv]
    rwa [show ((Real.log (p : ℝ) : ℝ) : ℂ) * z * (1 - z)⁻¹ = newtonianFlickerAtom p s by unfold newtonianFlickerAtom; rw [hz_eq]; field_simp [hps_ne0, hps_sub1_ne0]] at hmul
  have hhas2 : HasSum (fun m : ℕ => ((Real.log (p : ℝ) : ℝ) : ℂ) / (p : ℂ) ^ (((m + 2 : ℕ) : ℂ) * s)) (newtonianTailAtom p s) := by
    have hmul : HasSum (fun m : ℕ => ((Real.log (p : ℝ) : ℝ) : ℂ) / (p : ℂ) ^ (((m + 2 : ℕ) : ℂ) * s)) (((Real.log (p : ℝ) : ℝ) : ℂ) * z ^ 2 * (1 - z)⁻¹) := (hgeom.mul_left (((Real.log (p : ℝ) : ℝ) : ℂ) * z ^ 2)).congr_fun fun m => by rw [mul_assoc, ← pow_add, add_comm 2 m, hz_pow (m + 2), div_eq_mul_inv]
    rwa [show ((Real.log (p : ℝ) : ℝ) : ℂ) * z ^ 2 * (1 - z)⁻¹ = newtonianTailAtom p s by unfold newtonianTailAtom; rw [hz_eq]; field_simp [hps_ne0, hps_sub1_ne0]] at hmul
  have hbd : ‖newtonianFlickerAtom p s - newtonianPrimeMode p s‖ ≤ Real.log (p : ℝ) / (‖(p : ℂ) ^ s‖ * (‖(p : ℂ) ^ s‖ - 1)) := by
    rw [show newtonianFlickerAtom p s - newtonianPrimeMode p s = newtonianTailAtom p s by rw [hsplit]; ring]; unfold newtonianTailAtom
    rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hlog_pos.le]
    exact div_le_div_of_nonneg_left hlog_pos.le (mul_pos (by linarith) (by linarith)) (mul_le_mul_of_nonneg_left (by simpa [norm_one] using norm_sub_norm_le ((p : ℂ) ^ s) 1) (norm_nonneg _))
  exact ⟨h_gt1, hz_norm, hps_ne0, hps_ne1, hsplit, ⟨hhas1.summable, hhas1.tsum_eq⟩, ⟨hhas2.summable, hhas2.tsum_eq⟩, hbd⟩
/-- **Newtonian Exponent Pencil & `k ≥ 2` Euler-Tail Weld (`14A-M1` × `15-M4`):** -/
theorem newtonianFlickerAtom_euler_pencil_and_tail_weld
    {σ : ℝ} (hσ : 1 / 2 < σ) {B : ℕ} (hB : 2 ≤ B) {s : ℂ} (hs_re : s.re = σ) {χ : ℕ → ℂ} (hχ : ∀ n : ℕ, ‖χ n‖ ≤ 1) :
    (∀ {p : ℕ}, 2 ≤ p → newtonianFlickerAtom p s = newtonianPrimeMode p s + newtonianTailAtom p s ∧
      ∑' m : ℕ, ((Real.log (p : ℝ) : ℝ) : ℂ) / (p : ℂ) ^ (((m + 2 : ℕ) : ℂ) * s) = newtonianTailAtom p s) ∧
    (∀ {k : ℕ}, 2 ≤ k → newtonianDisk085 k (u085 ((k : ℂ) * s)) ∧ ‖u085 ((k : ℂ) * s) - (1 / 2 : ℂ)‖ < 1 / 2) ∧
    (σ < 1 → inOpenCrescent085 (u085 s) ∧ ∀ {k : ℕ}, 2 ≤ k → ¬ inOpenCrescent085 (u085 ((k : ℂ) * s))) ∧
    (∀ {s₀ : ℂ}, s₀ ≠ 0 → s₀.re = 1 / 2 → ∀ {k : ℕ}, 1 ≤ k → newtonianCircle085 k (u085 ((k : ℂ) * s₀))) ∧
    (Summable (eulerTailHigherPowerAt χ s B) ∧
      ‖∑' j : ℕ, eulerTailHigherPowerAt χ s B j‖ ≤ ((1 / (2 * (1 - (2 : ℝ) ^ (-σ)))) / (2 * σ - 1)) * (B : ℝ) ^ (1 - 2 * σ)) := by
  have h15 := newtonian_k_ge_2_euler_tail_abs_bound hσ hB hs_re hχ
  refine ⟨fun {p} hp => let hw := newtonianFlickerAtom_cpow_split_and_series hp (by linarith : 0 < s.re); ⟨hw.2.2.2.2.1, hw.2.2.2.2.2.2.1.2⟩,
    h15.1, fun hσ1 => let hp := u085_newtonian_exponent_pencil.2 (hs_re ▸ hσ) (hs_re ▸ hσ1); ⟨hp.1, fun hk => (hp.2 hk).2.2⟩,
    fun {_} hs0 hre {_} hk => (u085_newtonian_exponent_pencil.1 hs0 hre).1 hk, h15.2.2.2⟩
/-- **Stage-10 Run 24 (`25-M1a`) Master Typed `FPSK`, Schur Contraction & Newtonian Tail Bundle:** -/
theorem v3_rh_typedFPSK_schur_contraction_newtonian_bundle :
    (∀ {W d : ℕ}, 1 ≤ W → Function.Injective (mkTypedFPSKRecord W d)) ∧
    (∀ {m : ℕ} (M : Fin 4 → Matrix (Fin m) (Fin m) ℝ) (α β : Fin 4), α ≠ β →
      ∀ u w : Fin 4 × Fin m → ℝ, dotProduct (v4Proj α u) ((v4ConvOp M) *ᵥ (v4Proj β w)) = 0) ∧
    (∀ {n : ℕ} (D_plus R_plus : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ), 0 < quadForm D_plus x →
      ((0 < quadForm (D_plus + R_plus) x ∧ quadForm (D_plus + R_plus) x < 2 * quadForm D_plus x) ↔ |quadForm R_plus x| < quadForm D_plus x)) ∧
    (∀ (X : ℕ) (S : Finset ℕ), S.card = (stratumS2 X S).card + (stratumS23 X S).card + (stratumSlow X S).card) ∧
    (∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (B : ℕ) {s : ℂ}, s ≠ 0 → inOpenCrescent085 (u085 s) →
      ‖ExactFlickerTheorem.RiemannHypothesis.Research.DirichletEulerTailGRHBridge.dirichletEulerTail χ B s - 1‖ < 1 →
        1 / 2 < s.re ∧ s.re < 1 ∧ DirichletCharacter.LFunction χ s ≠ 0) :=
  ⟨fun hW => (typedFPSKRecord_injective hW).1, fun M α β hne u w => ((mod12_v4_four_channel_schur_projections M).2.2.2.1 α β hne u w).2,
   fun D R x hD => (whitened_contraction_quadForm_iff D R x hD).1, fun X S => (stratum026_conservation_and_lpf_bounds X S (fun _ => 0)).2.2.2.2.1,
   fun {_} _ χ B {_} hs hc hb => let hr := dirichletL_crescent_zeroFree_of_eulerTail_unitBall χ B hs hc hb; ⟨hr.1, hr.2.1, hr.2.2.2⟩⟩

end
end ExactFlickerTheorem.RiemannHypothesis.Research.TypedFPSKSchurContractionAndNewtonianTailBridge
