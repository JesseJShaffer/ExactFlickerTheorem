module

public import FlickerWaveform.FactorialPrimorial_Anchor_Lighthouse
public import Topologies.GeometricTopologies
public import Topologies.ModularSignatures
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Algebra.Polynomial.Roots

set_option autoImplicit false

namespace ExactFlickerTheorem.FlickerWaveform.SquariorialCuborial_Anchor_Lighthouse

@[expose] public section

/-- Full Squareorial Lighthouse `Sq#(N) = (primorialUpTo N)^2 = ∏_{p ≤ N} p^2`. -/
def squareorialLighthouse (N : ℕ) : ℕ :=
  (FactorialPrimorial_Anchor_Lighthouse.primorialLighthouse N) ^ 2

/-- Full Cuborial Lighthouse `Cb#(N) = (primorialUpTo N)^3 = ∏_{p ≤ N} p^3`. -/
def cuborialLighthouse (N : ℕ) : ℕ :=
  (FactorialPrimorial_Anchor_Lighthouse.primorialLighthouse N) ^ 3

/-- Horizon-graded Squariorial `A_{SQ}(N) = (∏_{p ≤ N} p) * (∏_{p^2 ≤ N} p^2)` and Cubeorial `A_C(N) = A_{SQ}(N) * (∏_{p^3 ≤ N} p^3)`
    (`BurauPrefixTensor_v4` §3: at `N = 10`, `A_P = 210, A_{SQ} = 210 * 36 = 7560, A_C = 7560 * 8 = 60480`). -/
def horizonGradedSquariorial (N : ℕ) : ℕ :=
  let P1 := (Finset.Icc 2 N).filter (fun p => Topologies.Domains.PvenDomains.detectionZeroSupport p == ∅)
  let P2 := P1.filter (fun p => p * p ≤ N)
  (∏ p ∈ P1, p) * (∏ p ∈ P2, p ^ 2)

def horizonGradedCubeorial (N : ℕ) : ℕ :=
  let P3 := ((Finset.Icc 2 N).filter (fun p => Topologies.Domains.PvenDomains.detectionZeroSupport p == ∅)).filter
    (fun p => p ^ 3 ≤ N)
  horizonGradedSquariorial N * (∏ p ∈ P3, p ^ 3)

/-- Unit quadratic residue tracks `QRUnits(W)` and unit cubic residue tracks `CubeUnits(W)`,
    definitional aliases (`abbrev`) of `Topologies.ModularSignatures.unitQuadraticResidues` / `unitCubicResidues`. -/
abbrev qrUnitResidues : ℕ → Finset ℕ :=
  Topologies.ModularSignatures.unitQuadraticResidues

abbrev cubeUnitResidues : ℕ → Finset ℕ :=
  Topologies.ModularSignatures.unitCubicResidues

theorem squareorial_dual_band_phase_and_carry_lock {N p X t : ℕ}
    (hp : Nat.Prime p) (hpN : p ≤ N) :
    let Sq := squareorialLighthouse N
    (X + t * Sq) % p = X % p ∧
    ((X + t * Sq) / p) % p = (X / p) % p ∧
    (X + t * Sq) % (p ^ 2) = X % (p ^ 2) := by
  dsimp only
  obtain ⟨k, hk⟩ : p ∣ FactorialPrimorial_Anchor_Lighthouse.primorialLighthouse N :=
    (PrimePulseGenerator.FactorialPrimorialGeneratorSource.prime_dvd_primorialUpTo_iff hp).mpr hpN
  have hSq_eq : squareorialLighthouse N = (k ^ 2) * (p ^ 2) := by
    unfold squareorialLighthouse; rw [hk]; ring
  have hSq_p : t * squareorialLighthouse N = (t * k ^ 2 * p) * p := by rw [hSq_eq]; ring
  have hSq_p2 : t * squareorialLighthouse N = (t * k ^ 2) * (p ^ 2) := by rw [hSq_eq]; ring
  refine ⟨?_, ?_, ?_⟩
  · rw [hSq_p, Nat.add_mul_mod_self_right]
  · rw [hSq_p, Nat.add_mul_div_right X _ hp.pos, Nat.add_mul_mod_self_right]
  · rw [hSq_p2, Nat.add_mul_mod_self_right]

theorem cuborial_triadic_rsc_depth_lock {N p X t : ℕ}
    (hp : Nat.Prime p) (hpN : p ≤ N) :
    let Cb := cuborialLighthouse N
    (X + t * Cb) % (p ^ 3) = X % (p ^ 3) := by
  dsimp only
  obtain ⟨k, hk⟩ : p ∣ FactorialPrimorial_Anchor_Lighthouse.primorialLighthouse N :=
    (PrimePulseGenerator.FactorialPrimorialGeneratorSource.prime_dvd_primorialUpTo_iff hp).mpr hpN
  have hCb : t * cuborialLighthouse N = (t * k ^ 3) * (p ^ 3) := by
    unfold cuborialLighthouse; rw [hk]; ring
  rw [hCb, Nat.add_mul_mod_self_right]

theorem horizonGraded_stage10_checkpoints :
    horizonGradedSquariorial 10 = 7560 ∧ horizonGradedCubeorial 10 = 60480 :=
  ⟨rfl, rfl⟩

private def powUnitResidues (d W : ℕ) : Finset ℕ :=
  (Topologies.ModularTopologies.unitResidueFinset W).image (fun u => (u ^ d) % W)

private theorem qr_eq_pow2 (W : ℕ) : qrUnitResidues W = powUnitResidues 2 W := by
  unfold qrUnitResidues Topologies.ModularSignatures.unitQuadraticResidues powUnitResidues
  congr 1; ext u; rw [sq]

private theorem cube_eq_pow3 (W : ℕ) : cubeUnitResidues W = powUnitResidues 3 W := rfl

private theorem powUnitResidues_mul_coprime (d A B : ℕ)
    (hA : 1 ≤ A) (hB : 1 ≤ B) (hcop : Nat.Coprime A B) :
    (powUnitResidues d (A * B)).card =
      (powUnitResidues d A).card * (powUnitResidues d B).card := by
  rw [← Finset.card_product]
  apply Finset.card_bij (fun r _ => (r % A, r % B))
  · intro r hr
    obtain ⟨u, hu_mem, rfl⟩ := Finset.mem_image.mp hr
    unfold Topologies.ModularTopologies.unitResidueFinset at hu_mem
    obtain ⟨_, hu_cop⟩ := Finset.mem_filter.mp hu_mem
    rw [Finset.mem_product]
    refine ⟨Finset.mem_image.mpr ⟨u % A, ?_, ?_⟩, Finset.mem_image.mpr ⟨u % B, ?_, ?_⟩⟩
    · unfold Topologies.ModularTopologies.unitResidueFinset
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt u hA), ?_⟩
      rw [Nat.Coprime, ← Nat.gcd_rec A u, Nat.gcd_comm]
      exact hu_cop.coprime_mul_right_right
    · dsimp only
      rw [Nat.mod_mod_of_dvd _ (dvd_mul_right A B), ← Nat.pow_mod]
    · unfold Topologies.ModularTopologies.unitResidueFinset
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt u hB), ?_⟩
      rw [Nat.Coprime, ← Nat.gcd_rec B u, Nat.gcd_comm]
      exact hu_cop.coprime_mul_left_right
    · dsimp only
      rw [Nat.mod_mod_of_dvd _ (dvd_mul_left B A), ← Nat.pow_mod]
  · intro r₁ hr₁ r₂ hr₂ heq
    obtain ⟨u₁, _, rfl⟩ := Finset.mem_image.mp hr₁
    obtain ⟨u₂, _, rfl⟩ := Finset.mem_image.mp hr₂
    have hAB : 0 < A * B := Nat.mul_pos hA hB
    have hlt₁ : (u₁ ^ d) % (A * B) < A * B := Nat.mod_lt _ hAB
    have hlt₂ : (u₂ ^ d) % (A * B) < A * B := Nat.mod_lt _ hAB
    have hmA : ((u₁ ^ d) % (A * B)) % A = ((u₂ ^ d) % (A * B)) % A := congrArg Prod.fst heq
    have hmB : ((u₁ ^ d) % (A * B)) % B = ((u₂ ^ d) % (A * B)) % B := congrArg Prod.snd heq
    have hmodEq : (u₁ ^ d) % (A * B) ≡ (u₂ ^ d) % (A * B) [MOD A * B] :=
      (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨hmA, hmB⟩
    change ((u₁ ^ d) % (A * B)) % (A * B) = ((u₂ ^ d) % (A * B)) % (A * B) at hmodEq
    rwa [Nat.mod_eq_of_lt hlt₁, Nat.mod_eq_of_lt hlt₂] at hmodEq
  · rintro ⟨rA, rB⟩ hmem
    rw [Finset.mem_product] at hmem
    obtain ⟨hrA, hrB⟩ := hmem
    obtain ⟨uA, huA_mem, rfl⟩ := Finset.mem_image.mp hrA
    obtain ⟨uB, huB_mem, rfl⟩ := Finset.mem_image.mp hrB
    unfold Topologies.ModularTopologies.unitResidueFinset at huA_mem huB_mem
    obtain ⟨_, huA_cop⟩ := Finset.mem_filter.mp huA_mem
    obtain ⟨_, huB_cop⟩ := Finset.mem_filter.mp huB_mem
    let crt := Nat.chineseRemainder hcop uA uB
    let u := crt.val % (A * B)
    have hAB : 0 < A * B := Nat.mul_pos hA hB
    have hu_lt : u < A * B := Nat.mod_lt _ hAB
    have hu_modA : u % A = uA % A := by
      dsimp only [u]; rw [Nat.mod_mod_of_dvd _ (dvd_mul_right A B)]; exact crt.property.1
    have hu_modB : u % B = uB % B := by
      dsimp only [u]; rw [Nat.mod_mod_of_dvd _ (dvd_mul_left B A)]; exact crt.property.2
    have hu_in : u ∈ Topologies.ModularTopologies.unitResidueFinset (A * B) := by
      unfold Topologies.ModularTopologies.unitResidueFinset
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hu_lt, ?_⟩
      have hcA : Nat.Coprime u A := by
        rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec A u, hu_modA, ← Nat.gcd_rec A uA, Nat.gcd_comm]
        exact huA_cop
      have hcB : Nat.Coprime u B := by
        rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec B u, hu_modB, ← Nat.gcd_rec B uB, Nat.gcd_comm]
        exact huB_cop
      exact Nat.Coprime.mul_right hcA hcB
    refine ⟨(u ^ d) % (A * B), Finset.mem_image.mpr ⟨u, hu_in, rfl⟩, ?_⟩
    apply Prod.ext
    · dsimp only
      rw [Nat.mod_mod_of_dvd _ (dvd_mul_right A B), Nat.pow_mod u d A, hu_modA, ← Nat.pow_mod]
    · dsimp only
      rw [Nat.mod_mod_of_dvd _ (dvd_mul_left B A), Nat.pow_mod u d B, hu_modB, ← Nat.pow_mod]

private theorem powUnitResidues_two (d : ℕ) : (powUnitResidues d 2).card = 1 := by
  have hU2 : Topologies.ModularTopologies.unitResidueFinset 2 = {1} := by
    ext x
    unfold Topologies.ModularTopologies.unitResidueFinset
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
    constructor
    · rintro ⟨hlt, hcop⟩
      rcases x with _ | _ | k
      · simp at hcop
      · rfl
      · linarith
    · rintro rfl; exact ⟨by norm_num, Nat.coprime_one_left 2⟩
  unfold powUnitResidues
  rw [hU2, Finset.image_singleton, one_pow, Finset.card_singleton]

private theorem odd_prime_unitResidueFinset_eq_Ico {p : ℕ} (hp : Nat.Prime p) :
    Topologies.ModularTopologies.unitResidueFinset p = Finset.Ico 1 p := by
  ext u
  unfold Topologies.ModularTopologies.unitResidueFinset
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
  constructor
  · rintro ⟨hlt, hcop⟩
    rcases eq_or_lt_of_le (Nat.zero_le u) with rfl | hpos
    · have hp1 : p = 1 := (Nat.coprime_zero_left p).mp hcop
      linarith [hp.two_le]
    · exact ⟨hpos, hlt⟩
  · rintro ⟨h1, hlt⟩
    refine ⟨hlt, (hp.coprime_iff_not_dvd.mpr fun hdvd => ?_).symm⟩
    exact absurd (Nat.le_of_dvd h1 hdvd) (not_le_of_gt hlt)

private theorem qr_card_odd_prime {p : ℕ} (hp : Nat.Prime p) (hp3 : 3 ≤ p) :
    2 * (powUnitResidues 2 p).card = p - 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hp_odd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by linarith)
  have hcard_U : (Finset.Ico 1 p).card = p - 1 := Nat.card_Ico 1 p
  unfold powUnitResidues
  rw [odd_prime_unitResidueFinset_eq_Ico hp]
  set f : ℕ → ℕ := fun u => (u ^ 2) % p
  set Im := (Finset.Ico 1 p).image f
  have h_fibers : ∀ y ∈ Im, ((Finset.Ico 1 p).filter (fun u => f u = y)).card = 2 := by
    intro y hy
    obtain ⟨u, hu_mem, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨hu1, hup⟩ := Finset.mem_Ico.mp hu_mem
    have hpu_mem : p - u ∈ Finset.Ico 1 p :=
      Finset.mem_Ico.mpr ⟨Nat.le_sub_of_add_le (by linarith), Nat.sub_lt (by linarith) (by linarith)⟩
    have hne : u ≠ p - u := by
      intro heq
      have h2u : 2 * u = p := by linarith [Nat.sub_add_cancel (le_of_lt hup)]
      have h0 : p % 2 = 0 := by rw [← h2u, Nat.mul_mod_right]
      linarith
    have hset : (Finset.Ico 1 p).filter (fun v => f v = f u) = {u, p - u} := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hv_mem, hfv⟩
        obtain ⟨_, hvp⟩ := Finset.mem_Ico.mp hv_mem
        have hcast : ((f v : ℕ) : ZMod p) = ((f u : ℕ) : ZMod p) := congrArg Nat.cast hfv
        simp only [f, ZMod.natCast_mod, Nat.cast_pow] at hcast
        have hfac : ((v : ZMod p) - (u : ZMod p)) * ((v : ZMod p) + (u : ZMod p)) = 0 := by
          calc
            ((v : ZMod p) - (u : ZMod p)) * ((v : ZMod p) + (u : ZMod p))
                = (v : ZMod p) ^ 2 - (u : ZMod p) ^ 2 := by ring
            _ = 0 := sub_eq_zero.mpr hcast
        rcases mul_eq_zero.mp hfac with hsub | hadd
        · left
          have hval := congrArg ZMod.val (sub_eq_zero.mp hsub)
          rwa [ZMod.val_natCast_of_lt hvp, ZMod.val_natCast_of_lt hup] at hval
        · right
          have hpu_lt : p - u < p := Nat.sub_lt (by linarith) (by linarith)
          have hz_eq : (v : ZMod p) = ((p - u : ℕ) : ZMod p) := by
            rw [Nat.cast_sub (le_of_lt hup), ZMod.natCast_self, zero_sub]
            exact eq_neg_of_add_eq_zero_left hadd
          have hval := congrArg ZMod.val hz_eq
          rwa [ZMod.val_natCast_of_lt hvp, ZMod.val_natCast_of_lt hpu_lt] at hval
      · rintro (rfl | rfl)
        · exact ⟨hu_mem, rfl⟩
        · refine ⟨hpu_mem, ?_⟩
          have hpu_lt : p - u < p := Nat.sub_lt (by linarith) (by linarith)
          have hz_sq : (((p - u : ℕ) : ZMod p) ^ 2) = (u : ZMod p) ^ 2 := by
            rw [Nat.cast_sub (le_of_lt hup), ZMod.natCast_self]
            ring
          have hval := congrArg ZMod.val hz_sq
          simpa only [f, ← Nat.cast_pow, ZMod.val_natCast] using hval
    rw [hset, Finset.card_pair hne]
  have hsum := Finset.card_eq_sum_card_image f (Finset.Ico 1 p)
  rw [hcard_U] at hsum
  calc
    2 * Im.card = ∑ _y ∈ Im, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ = ∑ y ∈ Im, ((Finset.Ico 1 p).filter (fun u => f u = y)).card :=
        (Finset.sum_congr rfl h_fibers).symm
    _ = p - 1 := hsum.symm

private theorem cube_card_odd_prime {p : ℕ} (hp : Nat.Prime p) (hp3 : 3 ≤ p) :
    Nat.gcd 3 (p - 1) * (powUnitResidues 3 p).card = p - 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hp_sub_add : (p - 1) + 1 = p := Nat.sub_add_cancel hp.pos
  unfold powUnitResidues
  rw [odd_prime_unitResidueFinset_eq_Ico hp]
  set f : ℕ → ℕ := fun u => (u ^ 3) % p
  set Im := (Finset.Ico 1 p).image f
  have hcard_U : (Finset.Ico 1 p).card = p - 1 := Nat.card_Ico 1 p
  by_cases hdvd3 : 3 ∣ (p - 1)
  · obtain ⟨m, hm⟩ := hdvd3
    have hm_pos : 1 ≤ m := by
      rcases m with _ | m'
      · linarith
      · exact Nat.succ_pos m'
    have hgcd3 : Nat.gcd 3 (p - 1) = 3 := Nat.gcd_eq_left ⟨m, hm⟩
    rw [hgcd3]
    have h_fib_le3 : ∀ y ∈ Im, ((Finset.Ico 1 p).filter (fun u => f u = y)).card ≤ 3 := by
      intro y _
      let P_poly : Polynomial (ZMod p) := Polynomial.X ^ 3 - Polynomial.C (y : ZMod p)
      have hdeg3 : P_poly.natDegree = 3 :=
        Polynomial.natDegree_X_pow_sub_C (n := 3) (a := (y : ZMod p))
      have hP_ne0 : P_poly ≠ 0 := by
        intro h0; rw [h0, Polynomial.natDegree_zero] at hdeg3; norm_num at hdeg3
      have hinj : Set.InjOn (fun u : ℕ => (u : ZMod p))
          (((Finset.Ico 1 p).filter (fun u => f u = y)) : Set ℕ) := by
        intro u₁ hu₁ u₂ hu₂ heq
        have hlt₁ : u₁ < p := (Finset.mem_Ico.mp (Finset.mem_filter.mp hu₁).1).2
        have hlt₂ : u₂ < p := (Finset.mem_Ico.mp (Finset.mem_filter.mp hu₂).1).2
        have hval := congrArg ZMod.val heq
        rwa [ZMod.val_natCast_of_lt hlt₁, ZMod.val_natCast_of_lt hlt₂] at hval
      calc
        ((Finset.Ico 1 p).filter (fun u => f u = y)).card
            = (((Finset.Ico 1 p).filter (fun u => f u = y)).image (fun u : ℕ => (u : ZMod p))).card :=
              (Finset.card_image_of_injOn hinj).symm
        _ ≤ P_poly.roots.toFinset.card := by
              apply Finset.card_le_card
              intro z hz
              obtain ⟨u, hu_mem, rfl⟩ := Finset.mem_image.mp hz
              have hfu : (u ^ 3) % p = y := (Finset.mem_filter.mp hu_mem).2
              rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne0, Polynomial.IsRoot]
              dsimp only [P_poly]
              simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
                Polynomial.eval_C, sub_eq_zero]
              rw [← hfu, ZMod.natCast_mod, Nat.cast_pow]
        _ ≤ P_poly.roots.card := Multiset.toFinset_card_le _
        _ ≤ P_poly.natDegree := Polynomial.card_roots' P_poly
        _ = 3 := hdeg3
    have h_im_le_m : Im.card ≤ m := by
      let Q_poly : Polynomial (ZMod p) := Polynomial.X ^ m - Polynomial.C (1 : ZMod p)
      have hQ_deg : Q_poly.natDegree = m :=
        Polynomial.natDegree_X_pow_sub_C (n := m) (a := (1 : ZMod p))
      have hQ_ne0 : Q_poly ≠ 0 := by
        intro h0; rw [h0, Polynomial.natDegree_zero] at hQ_deg; linarith
      have hinj : Set.InjOn (fun y : ℕ => (y : ZMod p)) (Im : Set ℕ) := by
        intro y₁ hy₁ y₂ hy₂ heq
        obtain ⟨u₁, _, rfl⟩ := Finset.mem_image.mp hy₁
        obtain ⟨u₂, _, rfl⟩ := Finset.mem_image.mp hy₂
        have hlt₁ : f u₁ < p := Nat.mod_lt _ hp.pos
        have hlt₂ : f u₂ < p := Nat.mod_lt _ hp.pos
        have hval := congrArg ZMod.val heq
        rwa [ZMod.val_natCast_of_lt hlt₁, ZMod.val_natCast_of_lt hlt₂] at hval
      calc
        Im.card = (Im.image (fun y : ℕ => (y : ZMod p))).card :=
            (Finset.card_image_of_injOn hinj).symm
        _ ≤ Q_poly.roots.toFinset.card := by
              apply Finset.card_le_card
              intro z hz
              obtain ⟨y, hy_mem, rfl⟩ := Finset.mem_image.mp hz
              obtain ⟨u, hu_mem, rfl⟩ := Finset.mem_image.mp hy_mem
              obtain ⟨hu1, hup⟩ := Finset.mem_Ico.mp hu_mem
              rw [Multiset.mem_toFinset, Polynomial.mem_roots hQ_ne0, Polynomial.IsRoot]
              dsimp only [Q_poly, f]
              simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
                Polynomial.eval_C, sub_eq_zero, ZMod.natCast_mod, Nat.cast_pow]
              rw [← pow_mul, ← hm]
              have hu_ne0 : (u : ZMod p) ≠ 0 := fun h0 => by
                have hval := congrArg ZMod.val h0
                rw [ZMod.val_natCast_of_lt hup, ZMod.val_zero] at hval; linarith
              exact ZMod.pow_card_sub_one_eq_one hu_ne0
        _ ≤ Q_poly.roots.card := Multiset.toFinset_card_le _
        _ ≤ Q_poly.natDegree := Polynomial.card_roots' Q_poly
        _ = m := hQ_deg
    have h_ge : p - 1 ≤ 3 * Im.card := by
      have hsum := Finset.card_eq_sum_card_image f (Finset.Ico 1 p)
      rw [hcard_U] at hsum
      calc
        p - 1 = ∑ y ∈ Im, ((Finset.Ico 1 p).filter (fun u => f u = y)).card := hsum
        _ ≤ ∑ _y ∈ Im, 3 := Finset.sum_le_sum h_fib_le3
        _ = 3 * Im.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    exact le_antisymm (by linarith) h_ge
  · have hp3_pr : Nat.Prime 3 := by norm_num
    have hcop3 : Nat.Coprime 3 (p - 1) := hp3_pr.coprime_iff_not_dvd.mpr hdvd3
    rw [hcop3.gcd_eq_one, one_mul]
    have hinj : Set.InjOn f ((Finset.Ico 1 p) : Set ℕ) := by
      intro u₁ hu₁ u₂ hu₂ hfu
      obtain ⟨hu₁_1, hu₁_p⟩ := Finset.mem_Ico.mp hu₁
      obtain ⟨hu₂_1, hu₂_p⟩ := Finset.mem_Ico.mp hu₂
      have hu₁_ne0 : (u₁ : ZMod p) ≠ 0 := fun h0 => by
        have hv := congrArg ZMod.val h0
        rw [ZMod.val_natCast_of_lt hu₁_p, ZMod.val_zero] at hv; linarith
      have hu₂_ne0 : (u₂ : ZMod p) ≠ 0 := fun h0 => by
        have hv := congrArg ZMod.val h0
        rw [ZMod.val_natCast_of_lt hu₂_p, ZMod.val_zero] at hv; linarith
      have hcube_eq : (u₁ : ZMod p) ^ 3 = (u₂ : ZMod p) ^ 3 := by
        have hcast : ((f u₁ : ℕ) : ZMod p) = ((f u₂ : ℕ) : ZMod p) := congrArg Nat.cast hfu
        simpa only [f, ZMod.natCast_mod, Nat.cast_pow] using hcast
      have hp1_pos : 0 < p - 1 := by linarith
      let k := ((Nat.gcdA 3 (p - 1)) % ((p - 1 : ℕ) : ℤ)).toNat
      have hk_mod : (3 : ℤ) * (k : ℤ) ≡ 1 [ZMOD ((p - 1 : ℕ) : ℤ)] := by
        have hnonneg : 0 ≤ (Nat.gcdA 3 (p - 1)) % ((p - 1 : ℕ) : ℤ) :=
          Int.emod_nonneg _ (by exact_mod_cast hp1_pos.ne')
        have hkZ : (k : ℤ) = (Nat.gcdA 3 (p - 1)) % ((p - 1 : ℕ) : ℤ) :=
          Int.toNat_of_nonneg hnonneg
        have h1 : (k : ℤ) ≡ Nat.gcdA 3 (p - 1) [ZMOD ((p - 1 : ℕ) : ℤ)] := by
          rw [hkZ]; exact Int.mod_modEq _ _
        have h2 : (3 : ℤ) * Nat.gcdA 3 (p - 1) ≡ 1 [ZMOD ((p - 1 : ℕ) : ℤ)] := by
          simpa [hcop3.gcd_eq_one] using Int.gcd_a_modEq 3 (p - 1)
        exact (h1.mul_left 3).trans h2
      have h3k_mod : (3 * k) % (p - 1) = 1 := by
        have hlt1 : 1 < p - 1 := by linarith
        change ((3 * k : ℕ) : ℤ) % ((p - 1 : ℕ) : ℤ) = (1 : ℤ) % ((p - 1 : ℕ) : ℤ) at hk_mod
        rw [Int.emod_eq_of_lt zero_le_one (by exact_mod_cast hlt1)] at hk_mod
        exact_mod_cast hk_mod
      have h3k_eq : 3 * k = (p - 1) * ((3 * k) / (p - 1)) + 1 := by
        have hdm := Nat.div_add_mod (3 * k) (p - 1)
        rw [h3k_mod] at hdm; exact hdm.symm
      have hpow_id : ∀ z : ZMod p, z ≠ 0 → (z ^ 3) ^ k = z := by
        intro z hz
        rw [← pow_mul, h3k_eq, pow_add, pow_one, pow_mul,
          ZMod.pow_card_sub_one_eq_one hz, one_pow, one_mul]
      have hz_eq : (u₁ : ZMod p) = (u₂ : ZMod p) := by
        rw [← hpow_id (u₁ : ZMod p) hu₁_ne0, ← hpow_id (u₂ : ZMod p) hu₂_ne0, hcube_eq]
      have hval := congrArg ZMod.val hz_eq
      rwa [ZMod.val_natCast_of_lt hu₁_p, ZMod.val_natCast_of_lt hu₂_p] at hval
    rw [Finset.card_image_of_injOn hinj, hcard_U]

private theorem sq_cb_compression_ind (S : Finset ℕ)
    (h2_not : 2 ∉ S) (hS_odd_pr : ∀ p ∈ S, Nat.Prime p ∧ 3 ≤ p) :
    2 ^ S.card * (powUnitResidues 2 (2 * ∏ p ∈ S, p)).card = (2 * ∏ p ∈ S, p).totient ∧
    (∏ p ∈ S, Nat.gcd 3 (p - 1)) * (powUnitResidues 3 (2 * ∏ p ∈ S, p)).card =
      (2 * ∏ p ∈ S, p).totient := by
  induction S using Finset.induction_on with
  | empty =>
    simp [powUnitResidues_two, Nat.totient_prime Nat.prime_two]
  | @insert q T hqT ih =>
    obtain ⟨hq_pr, hq3⟩ := hS_odd_pr q (Finset.mem_insert_self q T)
    have hT_pr : ∀ p ∈ T, Nat.Prime p ∧ 3 ≤ p :=
      fun p hp => hS_odd_pr p (Finset.mem_insert_of_mem hp)
    have h2_not_T : 2 ∉ T := fun h2T => h2_not (Finset.mem_insert_of_mem h2T)
    obtain ⟨ih_sq, ih_cb⟩ := ih h2_not_T hT_pr
    set M := 2 * ∏ p ∈ T, p
    have hM_pos : 1 ≤ M := by
      dsimp only [M]
      apply Nat.mul_pos (by norm_num)
      apply Nat.pos_of_ne_zero
      rw [Finset.prod_ne_zero_iff]
      exact fun p hp => (hT_pr p hp).1.ne_zero
    have hcop_qM : Nat.Coprime q M := by
      dsimp only [M]
      apply Nat.Coprime.mul_right
      · exact (Nat.coprime_primes hq_pr Nat.prime_two).mpr (by linarith)
      · have hcop_prod : ∀ U : Finset ℕ, q ∉ U → (∀ p ∈ U, Nat.Prime p) →
            Nat.Coprime q (∏ p ∈ U, p) := by
          intro U
          induction U using Finset.induction_on with
          | empty => intros; simp
          | @insert r V hrV ihV =>
            intro hq_not_UV hpr_UV
            rw [Finset.prod_insert hrV]
            have hr_pr := hpr_UV r (Finset.mem_insert_self r V)
            have hqr_ne : q ≠ r := fun heq => hq_not_UV (heq ▸ Finset.mem_insert_self r V)
            exact Nat.Coprime.mul_right ((Nat.coprime_primes hq_pr hr_pr).mpr hqr_ne)
              (ihV (fun h => hq_not_UV (Finset.mem_insert_of_mem h))
                (fun p hp => hpr_UV p (Finset.mem_insert_of_mem hp)))
        exact hcop_prod T hqT (fun p hp => (hT_pr p hp).1)
    have hprod_eq : 2 * ∏ p ∈ insert q T, p = q * M := by
      rw [Finset.prod_insert hqT]; dsimp only [M]; ring
    rw [hprod_eq, Finset.card_insert_of_notMem hqT, Finset.prod_insert hqT,
      powUnitResidues_mul_coprime 2 q M hq_pr.pos hM_pos hcop_qM,
      powUnitResidues_mul_coprime 3 q M hq_pr.pos hM_pos hcop_qM,
      Nat.totient_mul hcop_qM, Nat.totient_prime hq_pr]
    refine ⟨?_, ?_⟩
    · calc
        2 ^ (T.card + 1) * ((powUnitResidues 2 q).card * (powUnitResidues 2 M).card)
            = (2 * (powUnitResidues 2 q).card) * (2 ^ T.card * (powUnitResidues 2 M).card) := by ring
        _ = (q - 1) * M.totient := by rw [qr_card_odd_prime hq_pr hq3, ih_sq]
    · calc
        (Nat.gcd 3 (q - 1) * ∏ x ∈ T, Nat.gcd 3 (x - 1)) *
            ((powUnitResidues 3 q).card * (powUnitResidues 3 M).card)
            = (Nat.gcd 3 (q - 1) * (powUnitResidues 3 q).card) *
                ((∏ x ∈ T, Nat.gcd 3 (x - 1)) * (powUnitResidues 3 M).card) := by ring
        _ = (q - 1) * M.totient := by rw [cube_card_odd_prime hq_pr hq3, ih_cb]

/-- **`Step253b` Generalized Stage-`P` Squareorial & Cuborial Unit-Group Compression (`ResearchConvoBisections.pdf` p. 75):** -/
theorem squareorial_and_cuborial_unit_group_compression (P : Finset ℕ)
    (hP_primes : ∀ p ∈ P, Nat.Prime p) (h2_mem : 2 ∈ P) (_h_card : 2 ≤ P.card) :
    let W_P := ∏ p ∈ P, p
    let phi_W := (Topologies.ModularTopologies.unitResidueFinset W_P).card
    2 ^ (P.card - 1) * (qrUnitResidues W_P).card = phi_W ∧
    (∏ p ∈ P.erase 2, Nat.gcd 3 (p - 1)) * (cubeUnitResidues W_P).card = phi_W := by
  dsimp only
  rw [qr_eq_pow2, cube_eq_pow3, PrefixCoset_Definition.unitResidueFinset_card_eq_totient]
  have hP_ins : P = insert 2 (P.erase 2) := (Finset.insert_erase h2_mem).symm
  have hS_card : (P.erase 2).card = P.card - 1 := Finset.card_erase_of_mem h2_mem
  have hprod : ∏ p ∈ P, p = 2 * ∏ p ∈ P.erase 2, p := by
    conv_lhs => rw [hP_ins]
    exact Finset.prod_insert (Finset.notMem_erase 2 P)
  rw [← hS_card, hprod]
  apply sq_cb_compression_ind (P.erase 2) (Finset.notMem_erase 2 P)
  intro p hp
  have hp_pr := hP_primes p (Finset.mem_of_mem_erase hp)
  exact ⟨hp_pr, lt_of_le_of_ne hp_pr.two_le (Finset.ne_of_mem_erase hp).symm⟩

/-- **`Step253b` Difference-of-Squares Mod-24 & Difference-of-Cubes Pseudoprime Step Laws (`ResearchConvoBisections.pdf` pp. 33, 74):** -/
theorem pseudoprime_diff_squares_mod24_and_cubes (T δ : ℕ) :
    (T + δ) ^ 2 - T ^ 2 = δ * (2 * T + δ) ∧
    (Nat.Coprime T 6 → Nat.Coprime (T + δ) 6 → 24 ∣ ((T + δ) ^ 2 - T ^ 2)) ∧
    (T + δ) ^ 3 - T ^ 3 = δ * (3 * T ^ 2 + 3 * T * δ + δ ^ 2) := by
  refine ⟨Nat.sub_eq_of_eq_add (by ring), ?_, Nat.sub_eq_of_eq_add (by ring)⟩
  intro hc1 hc2
  have h_mod24 : ∀ u : ℕ, Nat.Coprime u 6 → (u * u) % 24 = 1 := by
    intro u hcu
    have h2 : u % 2 = 1 := by
      rcases Nat.mod_two_eq_zero_or_one u with h0 | h1
      · exfalso
        have hdvd1 : 2 ∣ 1 := hcu.gcd_eq_one ▸ Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h0) (by norm_num)
        norm_num at hdvd1
      · exact h1
    have h3 : u % 3 ≠ 0 := fun h0 => by
      have hdvd1 : 3 ∣ 1 := hcu.gcd_eq_one ▸ Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h0) (by norm_num)
      norm_num at hdvd1
    exact (Topologies.ModularSignatures.unit_sq_mod_twentyFour_eq_one h2 h3).1
  have hm1 : (T ^ 2) % 24 = 1 := by rw [sq]; exact h_mod24 T hc1
  have hm2 : ((T + δ) ^ 2) % 24 = 1 := by rw [sq]; exact h_mod24 (T + δ) hc2
  have hle : T ^ 2 ≤ (T + δ) ^ 2 := Nat.pow_le_pow_left (Nat.le_add_right T δ) 2
  have hd1 := Nat.div_add_mod (T ^ 2) 24
  have hd2 := Nat.div_add_mod ((T + δ) ^ 2) 24
  rw [hm1] at hd1; rw [hm2] at hd2
  have hdiv_le : T ^ 2 / 24 ≤ (T + δ) ^ 2 / 24 := Nat.div_le_div_right hle
  refine ⟨(T + δ) ^ 2 / 24 - T ^ 2 / 24, ?_⟩
  rw [Nat.mul_sub_left_distrib]
  apply Nat.sub_eq_of_eq_add
  linarith [Nat.sub_add_cancel (Nat.mul_le_mul_left 24 hdiv_le)]

end

end ExactFlickerTheorem.FlickerWaveform.SquariorialCuborial_Anchor_Lighthouse
