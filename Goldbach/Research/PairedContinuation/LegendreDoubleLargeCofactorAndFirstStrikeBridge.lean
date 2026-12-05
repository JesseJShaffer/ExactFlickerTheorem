module

public import Goldbach.Research.PairedContinuation.LegendreShadowStepAndVariationalCofactorBridge
public import Goldbach.Research.PairedContinuation.NewtonianAtomAndKorialRadixWitnessBridge
public import FTDM_Orthogonal_WaveModulator.SignedFullFTDMAndPseudoWaveformBridge

set_option autoImplicit false

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.LegendreDoubleLargeCofactorAndFirstStrikeBridge

open SelbergLambdaSquaredAndReversePlacementBridge
open HalfSumAdditiveRootAndCardanoBandBridge (halfSumZ cardano_band_collapse_odd_parity
  cardano_band_collapse_even_parity)
open OperationalWaveSumCommRingAndWalkBridge (sHat)
open LimitsAndBounds.GPFownershipRules
  (bigOmega_prime_eq_one bigOmega_mul_prime_gpf bigOmega_eq_one_imp_prime bigOmega_two_factor_unique)
open Topologies.Domains.ExactExponentDomains_PrimeEx
  (bigOmega eDepthExec eDepthExec_spec mem_primeDivisorSupport_iff primeDivisorSupport)
open LegendreHeadAlignedPulseAndPhaseFreeWideBridge (headClearPred shellIoc)
open LegendreExactSpeciesAndOverlapCreditBridge (cubic_cofactor_cutoff_of_isqrt)
open NewtonianAtomAndKorialRadixWitnessBridge (sixthAtomQuotient sixth_atom_readout)
open ExactFlickerTheorem.FTDM_Orthogonal_WaveModulator.SignedFullFTDMAndPseudoWaveformBridge

@[expose] public section

/-!
# `25-M3c` — Legendre Double Large Cofactor & First-Strike Bridge
Pure discrete `ℕ / ℤ / ℚ` bridge (`LAW-4` / `LAW-5`):
1. Square-shell anchor phase (`square_shell_anchor_phase`), double-large cofactor bound (`two_large_cofactor_bound`),
   second-axis slots (`secondAxisSlots`, `mem_secondAxisSlots_iff`, `secondAxisSlots_card`), rational reciprocal
   offset/slope identities (`reciprocal_offset_remainder`, `reciprocal_slope_drop`), two-axis Selberg
   domination (`divisorEnvelope`, `two_axis_selberg_domination`), and Timing-Burau quotient reciprocity
   (`physical_quotient_reciprocity`);
2. Common cutoff residual characterization (`common_cutoff_residual`, `common_cutoff_residual_allK`,
   `common_cutoff_residual_depthFive`), centered source cofactors (`centered_source_cofactors`,
   `centered_source_clip_stable`), first-strike & incomplete triple equivalences (`cofactor_first_strike_iff`,
   `first_owner_cofactor_at_most_two`, `incomplete_cofactor_root_iff`, `first_owner_incomplete_triple_iff`);
3. Integer Cardano 3-factor & `k`-factor band products (`threeFactorBand`, `threeFactorBand_exact`,
   `scaled_threeFactorBand_difference`, `factorBandProduct`, `factorBandProduct_exact`,
   `k_factor_band_difference`, `threeFactorBand_increases`) and fixed-prime semiprime test
   (`fixed_prime_semiprime_iff`).
-/

/-- Anchoring the index W+δ fixes the phase of each individual square-shell address. -/
theorem square_shell_anchor_phase {m W : ℤ} (aligned : m ∣ W) (δ s : ℤ) :
    m ∣ (W+δ)*(W+δ)+s ↔ m ∣ δ*δ+s := by
  rw [show (W+δ)*(W+δ)+s = W*(W+2*δ)+(δ*δ+s) by ring]
  exact dvd_add_right (dvd_mul_of_dvd_left aligned _)

/-- Two factors above the factorial-rung cutoff leave only a short physical cofactor. -/
theorem two_large_cofactor_bound {N h t p q : ℕ} (hN : 0 < N) (hh : 0 < h) (ht : 0 < t)
    (hp : N/h < p) (hq : N/h < q) (hu : t*p*q ≤ N*(N+2)) :
    N*t < (N+2)*h*h := by
  have a := (Nat.div_lt_iff_lt_mul hh).mp hp
  have b := (Nat.div_lt_iff_lt_mul hh).mp hq
  have sq : N*N < (p*h)*(q*h) := lt_of_lt_of_le
    (Nat.mul_lt_mul_of_pos_right a hN) (Nat.mul_le_mul_left (p*h) b.le)
  have top : t*(N*N) < N*(N+2)*(h*h) := calc
    t*(N*N) < t*((p*h)*(q*h)) := Nat.mul_lt_mul_of_pos_left sq ht
    _ = (t*p*q)*(h*h) := by ring
    _ ≤ N*(N+2)*(h*h) := Nat.mul_le_mul_right _ hu
  exact Nat.lt_of_mul_lt_mul_left (show N*(N*t) < N*((N+2)*h*h) by
    simpa only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using top)

/-- Physical second-coordinate addresses when the two divisibility moduli are d and e. -/
def secondAxisSlots (L U t d e v : ℕ) : Finset ℕ :=
  Finset.Ioc (L/(t*d*e*v)) (U/(t*d*e*v))

theorem mem_secondAxisSlots_iff {L U t d e v w : ℕ} (hp : 0 < t*d*e*v) :
    w ∈ secondAxisSlots L U t d e v ↔ L < t*(d*v)*(e*w) ∧ t*(d*v)*(e*w) ≤ U := by
  rw [secondAxisSlots, Finset.mem_Ioc, Nat.div_lt_iff_lt_mul hp, Nat.le_div_iff_mul_le hp]
  simp only [Nat.mul_comm, Nat.mul_left_comm]

theorem secondAxisSlots_card (L U t d e v : ℕ) :
    (secondAxisSlots L U t d e v).card = U/(t*d*e*v)-L/(t*d*e*v) := by
  simp [secondAxisSlots]

/-- The exact signed linear change and the positive quadratic correction at offset r. -/
theorem reciprocal_offset_remainder (z v r : ℚ) (hv : 0 < v) (hr : 0 ≤ r) :
    z/(v+r) - z/v + z*r/(v*v) = z*r*r/(v*v*(v+r)) := by
  have hv' := ne_of_gt hv
  have hvr := ne_of_gt (add_pos_of_pos_of_nonneg hv hr)
  field_simp
  ring

/-- The spread between two rational slopes can be bounded using integer endpoints alone. -/
theorem reciprocal_slope_drop (z v w : ℚ) (hv : 0 < v) (hw : 0 < w) :
    z/(v*v) - z/(w*w) = z*(w-v)*(w+v)/(v*v*w*w) := by
  have hv' := ne_of_gt hv
  have hw' := ne_of_gt hw
  field_simp
  ring

def divisorEnvelope (P : Finset ℕ) (lam : Finset ℕ → ℚ) (v : ℕ) : ℚ :=
  (∑ s ∈ P.powerset.filter (fun s => (∏ p ∈ s, p) ∣ v), lam s)^2

/-- Apply the kernel's square-divisor bound independently at the two physical coordinates. -/
theorem two_axis_selberg_domination (P : Finset ℕ) (lam : Finset ℕ → ℚ)
    (h0 : lam ∅ = 1) (v w : ℕ) :
    (if (∀ p ∈ P, ¬ p ∣ v) ∧ (∀ p ∈ P, ¬ p ∣ w) then (1 : ℚ) else 0) ≤
      divisorEnvelope P lam v * divisorEnvelope P lam w := by
  by_cases h : (∀ p ∈ P, ¬ p ∣ v) ∧ (∀ p ∈ P, ¬ p ∣ w)
  · rw [ite_eq_left h]
    have a := selbergSq_indicator_le P lam h0 v
    have b := selbergSq_indicator_le P lam h0 w
    rw [ite_eq_left h.1] at a
    rw [ite_eq_left h.2] at b
    simpa only [one_mul, divisorEnvelope] using mul_le_mul a b (by norm_num) (sq_nonneg _)
  · rw [ite_eq_right h]
    exact mul_nonneg (sq_nonneg _) (sq_nonneg _)

/-- EQ-120 reads both reciprocal coordinates of the actual Timing-Burau witness. -/
theorem physical_quotient_reciprocity {A n d : ℕ} (hA : 1 ≤ A) (hd : 1 ≤ d) (hle : d ≤ n) :
    let W := mkTDMBurauWaveShearWitness A hA d hd n
    n/W.u_cof = d + W.rem/W.u_cof ∧ n%W.u_cof = W.rem%W.u_cof := by
  change n/(n/d) = d + (n%d)/(n/d) ∧ n%(n/d) = (n%d)%(n/d)
  set Q := n/d
  have pos : 0 < Q := Nat.div_pos hle hd
  have addr : n = n%d + Q*d := by
    change n = n%d + (n/d)*d
    simpa only [Nat.add_comm, Nat.mul_comm] using (Nat.div_add_mod n d).symm
  constructor
  · conv_lhs => arg 1; rw [addr]
    rw [Nat.add_mul_div_left _ _ pos, Nat.add_comm]
  · conv_lhs => arg 1; rw [addr]
    rw [Nat.add_mul_mod_self_left]

/-- A complete peel at a common endpoint cutoff leaves the unit or the unique largest prime
    of the physical address. The cutoff can be shared by every positive row in the interval. -/
theorem common_cutoff_residual {x U b r : ℕ} (hx : 0 < x) (hu : x ≤ U) (hprod : b*r=x)
    (clear : ∀ p : ℕ, p.Prime → p ≤ U.sqrt → ¬p ∣ r) :
    r=1 ∨ (r.Prime ∧ U.sqrt < r ∧ ∀ p : ℕ, p.Prime → p ∣ x → p ≤ r) := by
  by_cases unit : r=1
  · exact Or.inl unit
  right
  have pos : 0 < b*r := hprod.symm ▸ hx
  have hb : 0 < b := Nat.pos_of_ne_zero (fun h => by simp [h] at pos)
  have hr : 0 < r := Nat.pos_of_ne_zero (fun h => by simp [h] at pos)
  have top : r ≤ U := ((Nat.le_mul_of_pos_left r hb).trans hprod.le).trans hu
  have pr : r.Prime := by
    by_contra composite
    have bound : r.minFac ≤ U.sqrt := Nat.le_sqrt.mpr (by
      simpa only [pow_two] using (Nat.minFac_sq_le_self hr composite).trans top)
    exact clear _ (Nat.minFac_prime unit) bound (Nat.minFac_dvd _)
  have above : U.sqrt < r := lt_of_not_ge (fun le => clear r pr le (dvd_refl _))
  have small : b < r := by
    by_contra! big
    have hsq := ((Nat.mul_le_mul_right r big).trans hprod.le).trans hu
    exact (not_le_of_gt above) (Nat.le_sqrt.mpr hsq)
  refine ⟨pr, above, ?_⟩
  intro p hp hd
  rw [← hprod] at hd
  exact (hp.dvd_mul.mp hd).elim
    (fun d => (Nat.le_of_dvd hb d).trans small.le) (fun d => Nat.le_of_dvd hr d)

/-- Apply X^k reciprocity to the peeled residual in native multiplicity and depth coordinates. -/
theorem common_cutoff_residual_allK {x U b r z k : ℕ} (hx : 1 ≤ x) (hu : x ≤ U) (hprod : b*r=x)
    (clear : headClearPred z r) (cut : U < (z+1)^k) :
    bigOmega r < k ∧ ∀ p : ℕ, p.Prime → eDepthExec r p < k := by
  have hr : 1 ≤ r := by
    apply Nat.pos_of_ne_zero
    intro zero
    rw [zero, mul_zero] at hprod
    exact (Nat.ne_of_gt hx) hprod.symm
  have divisor : r ∣ x := ⟨b, by rw [mul_comm]; exact hprod.symm⟩
  have hru := (Nat.le_of_dvd hx divisor).trans hu
  have lower : (z+1)^bigOmega r ≤ r := by
    calc
      _ = ∏ q ∈ primeDivisorSupport r, (z+1)^eDepthExec r q :=
        (Finset.prod_pow_eq_pow_sum _ _ _).symm
      _ ≤ ∏ q ∈ primeDivisorSupport r, q^eDepthExec r q := by
        refine Finset.prod_le_prod fun q hq => ?_
        obtain ⟨prime, dvd⟩ := (mem_primeDivisorSupport_iff hr).mp hq
        exact Nat.pow_le_pow_left (Nat.succ_le_of_lt (lt_of_not_ge (fun h => clear q prime h dvd))) _
      _ = r := LimitsAndBounds.CompositeKnowledgeRules.prod_primePower_eq_self hr
  have short : bigOmega r < k := lt_of_not_ge (fun h =>
    not_lt_of_ge ((Nat.pow_le_pow_right (Nat.succ_pos z) h).trans (lower.trans hru)) cut)
  refine ⟨short, fun p prime => ?_⟩
  by_cases h : p ∣ r
  · have mem := (mem_primeDivisorSupport_iff hr).mpr ⟨prime,h⟩
    exact (Finset.single_le_sum (fun q _ => Nat.zero_le (eDepthExec r q)) mem).trans_lt short
  · have zero : eDepthExec r p = 0 := by
      apply Nat.eq_zero_of_not_pos
      intro pos
      have pd := dvd_trans (pow_dvd_pow p pos) (eDepthExec_spec hr prime.two_le).1
      exact h (by simpa only [pow_one] using pd)
    rw [zero]
    exact (Nat.zero_le _).trans_lt short

/-- Below the sixth horizon, the residual already fits the depth-five register. -/
theorem common_cutoff_residual_depthFive {x U b r z : ℕ} (hx : 1 ≤ x) (hu : x ≤ U) (hprod : b*r=x)
    (clear : headClearPred z r) (cut : U < (z+1)^6) :
    bigOmega r ≤ 5 ∧ ∀ p : ℕ, p.Prime → sixthAtomQuotient r p = 0 ∧ eDepthExec r p ≤ 5 := by
  obtain ⟨omegaBound, depths⟩ := common_cutoff_residual_allK hx hu hprod clear cut
  refine ⟨Nat.le_of_lt_succ omegaBound, fun p pr => ?_⟩
  have hr : 1 ≤ r := Nat.pos_of_dvd_of_pos ⟨b, hprod.symm.trans (mul_comm _ _)⟩ hx
  have step := (sixth_atom_readout hr pr.two_le).1
  rw [step, Nat.div_eq_of_lt (depths p pr), Nat.cast_zero]
  exact ⟨rfl, Nat.le_of_lt_succ (depths p pr)⟩

/-- The shell clip on a source p near its midpoint has a linear quotient and a quadratic carry. -/
theorem centered_source_cofactors {p : ℕ} (hp : 0 < p) (d : ℕ) :
    let N := p+d
    N*N/p = p+2*d+d*d/p ∧
    (N*N+2*N)/p = p+2*d+2+(d*d+2*d)/p := by
  dsimp
  constructor
  · rw [show (p+d)*(p+d) = d*d+(p+2*d)*p by ring, Nat.add_mul_div_right _ _ hp, add_comm]
  · rw [show (p+d)*(p+d)+2*(p+d) = d*d+2*d+(p+2*d+2)*p by ring,
      Nat.add_mul_div_right _ _ hp, add_comm]

theorem centered_source_clip_stable {p d : ℕ} (hc : d*d+2*d < p) :
    let N := p+d
    (N*N+2*N)/p - N*N/p = 2 := by
  intro N
  obtain ⟨low, high⟩ := centered_source_cofactors ((Nat.zero_le _).trans_lt hc) d
  rw [high, low, Nat.div_eq_of_lt hc, Nat.div_eq_of_lt ((Nat.le_add_right _ _).trans_lt hc),
    add_zero, add_zero, Nat.add_sub_cancel_left]

/-- An exposed cofactor is composite exactly when it has a square-cutoff first strike. -/
theorem cofactor_first_strike_iff {q : ℕ} (hq : 2 ≤ q) :
    (∃ a : ℕ, a.Prime ∧ a ≤ q.sqrt ∧ a ∣ q) ↔ ¬q.Prime := by
  constructor
  · rintro ⟨a,pr,root,dvd⟩ qp
    exact (not_lt_of_ge root) (((Nat.prime_dvd_prime_iff_eq pr qp).mp dvd).symm ▸ Nat.sqrt_lt_self hq)
  · intro composite
    have hp := Nat.minFac_prime (show q ≠ 1 by linarith)
    have bound := Nat.minFac_sq_le_self (lt_trans Nat.zero_lt_one hq) composite
    exact ⟨_,hp,Nat.le_sqrt.mpr (by simpa only [pow_two] using bound),Nat.minFac_dvd q⟩

/-- With one first factor removed, the square-shell cofactor has at most two prime factors. -/
theorem first_owner_cofactor_at_most_two {N p q : ℕ} (hp : p.Prime) (above : N.sqrt < p)
    (prodRow : p*q ∈ shellIoc N) (clear : headClearPred p q) (hq : 1 ≤ q) :
    bigOmega q ≤ 2 := by
  have le := (Nat.le_div_iff_mul_le hp.pos).mpr (by
    simpa only [Nat.mul_comm] using (Finset.mem_Ioc.mp prodRow).2)
  have cut : q < (p+1)^3 :=
    (le.trans_lt (cubic_cofactor_cutoff_of_isqrt above le_rfl)).trans_le
      (Nat.pow_le_pow_left (Nat.le_succ p) _)
  exact Nat.le_of_lt_succ (common_cutoff_residual_allK hq le_rfl (Nat.one_mul q) clear cut).1

/-- A cofactor with two prime factors has incomplete square root exactly in the distinct case. -/
theorem incomplete_cofactor_root_iff {q : ℕ} (hq : 2 ≤ q) (two : bigOmega q = 2) :
    q.sqrt*q.sqrt < q ↔ ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ q = a*b := by
  constructor
  · intro incomplete
    obtain ⟨a,b,pa,pb,ordered,prodEq⟩ := (bigOmega_two_factor_unique hq).mp two
    refine ⟨a,b,pa,pb,lt_of_le_of_ne ordered (fun same => ?_),prodEq⟩
    rw [← same] at prodEq
    rw [prodEq, Nat.sqrt_eq] at incomplete
    exact (lt_irrefl _) incomplete
  · rintro ⟨a,b,pa,pb,ordered,prodEq⟩
    refine lt_of_le_of_ne (Nat.sqrt_le _) (fun sq => ?_)
    have hits : a ∣ q.sqrt ∧ b ∣ q.sqrt := by
      have ad : a ∣ q.sqrt*q.sqrt := sq.symm ▸ (prodEq.symm ▸ dvd_mul_right a b)
      have bd : b ∣ q.sqrt*q.sqrt := sq.symm ▸ (prodEq.symm ▸ dvd_mul_left b a)
      exact ⟨(pa.dvd_mul.mp ad).elim id id, (pb.dvd_mul.mp bd).elim id id⟩
    have both := ((Nat.coprime_primes pa pb).mpr ordered.ne).mul_dvd_of_dvd_of_dvd hits.1 hits.2
    have rootPos : 0 < q.sqrt := Nat.le_sqrt.mpr (by linarith)
    have roof := Nat.le_of_dvd rootPos both
    exact (not_le_of_gt (Nat.sqrt_lt_self hq)) (prodEq.trans_le roof)

/-- The squarefree-triprime read starts at the second first strike, with the first owner retained. -/
theorem first_owner_incomplete_triple_iff {N p q : ℕ} (hp : p.Prime) (above : N.sqrt < p)
    (row : p*q ∈ shellIoc N) (clear : headClearPred p q) (hq : 2 ≤ q) :
    ((∃ a : ℕ, a.Prime ∧ a ≤ q.sqrt ∧ a ∣ q) ∧ q.sqrt*q.sqrt < q) ↔
      ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ p < a ∧ a < b ∧ q = a*b := by
  constructor
  · rintro ⟨first,gap⟩
    have composite := (cofactor_first_strike_iff hq).mp first
    obtain ⟨s,sp,_,sd⟩ := first
    have qpos : 1 ≤ q := le_trans (by norm_num) hq
    have hit : s ∈ primeDivisorSupport q := (mem_primeDivisorSupport_iff qpos).mpr ⟨sp,sd⟩
    have depth : 1 ≤ eDepthExec q s := by
      apply Nat.pos_of_ne_zero
      intro zero
      exact (eDepthExec_spec qpos sp.two_le).2 (by simpa only [zero, zero_add, pow_one] using sd)
    have one : 1 ≤ bigOmega q := depth.trans (Finset.single_le_sum (fun a _ => Nat.zero_le (eDepthExec q a)) hit)
    have upper := first_owner_cofactor_at_most_two hp above row clear qpos
    have different : bigOmega q ≠ 1 := fun eq => composite (bigOmega_eq_one_imp_prime hq eq)
    have two : bigOmega q = 2 := le_antisymm upper (Nat.succ_le_of_lt (lt_of_le_of_ne one different.symm))
    obtain ⟨a,b,pa,pb,lt,prodEq⟩ := (incomplete_cofactor_root_iff hq two).mp gap
    exact ⟨a,b,pa,pb,lt_of_not_ge (fun h => clear a pa h (prodEq.symm ▸ dvd_mul_right _ _)),lt,prodEq⟩
  · rintro ⟨a,b,pa,pb,_,lt,prodEq⟩
    have two := (bigOmega_two_factor_unique hq).mpr ⟨a,b,pa,pb,lt.le,prodEq⟩
    have noPrime : ¬q.Prime := fun pr => by
      rw [bigOmega_prime_eq_one pr] at two
      norm_num at two
    exact ⟨(cofactor_first_strike_iff hq).mpr noPrime,
      (incomplete_cofactor_root_iff hq two).mpr ⟨a,b,pa,pb,lt,prodEq⟩⟩

/-- Flatten (x)(x+u)(x+v) using the two native integer Cardano parity rules. -/
def threeFactorBand (x u v : ℤ) : ℤ :=
  let b := u+v
  let c := u*v
  let a := halfSumZ x + (c-b+1)/2
  sHat a (a+x+b-1) + (c-b+1)%2*(x+b) - b*c

theorem threeFactorBand_exact (x u v : ℤ) : threeFactorBand x u v = x*(x+u)*(x+v) := by
  let b := u+v
  let c := u*v
  let s := (c-b+1)/2
  change sHat (halfSumZ x+s) (halfSumZ x+s+x+b-1) + (c-b+1)%2*(x+b) - b*c = _
  have euclid : (c-b+1)%2 + s*2 = c-b+1 := Int.emod_add_ediv_mul _ _
  rcases Int.emod_two_eq_zero_or_one (c-b+1) with h | h
  · have hs : 2*s = c-b+1 := by linarith
    rw [h, (cardano_band_collapse_odd_parity (X := x) hs).2]
    dsimp [b,c]
    ring
  · have hs : 2*s = c-b := by linarith
    have hv := cardano_band_collapse_even_parity (X := x) hs
    rw [h, one_mul]
    dsimp [b,c] at hv ⊢
    linear_combination hv

/-- A fixed peeled cofactor scales both addresses of a signed difference of triple blocks. -/
theorem scaled_threeFactorBand_difference (t x y u v u' v' : ℤ) :
    t*threeFactorBand y u' v' - t*threeFactorBand x u v =
      t*(y*(y+u')*(y+v') - x*(x+u)*(x+v)) := by
  rw [threeFactorBand_exact, threeFactorBand_exact, mul_sub]

/-- Group any ordered factor list in triples without expanding a degree-k polynomial. -/
def factorBandProduct : List ℤ → ℤ
  | [] => 1
  | [a] => a
  | [a,b] => a*b
  | a::b::c::rest => threeFactorBand a (b-a) (c-a) * factorBandProduct rest

theorem factorBandProduct_exact (fs : List ℤ) : factorBandProduct fs = fs.prod := by
  induction fs using factorBandProduct.induct <;>
    simp_all [factorBandProduct, threeFactorBand_exact, mul_assoc]

theorem k_factor_band_difference (a b : List ℤ) :
    b.prod-a.prod = factorBandProduct b-factorBandProduct a := by
  rw [factorBandProduct_exact, factorBandProduct_exact]

/-- Invert the band on each positive gap chart by integer bisection. -/
theorem threeFactorBand_increases {x y u v : ℤ} (hx : 0 < x) (hxy : x < y)
    (hu : 0 ≤ u) (hv : 0 ≤ v) : threeFactorBand x u v < threeFactorBand y u v := by
  rw [threeFactorBand_exact, threeFactorBand_exact]
  have h1 : x*(x+u) < y*(y+u) := by
    exact mul_lt_mul_of_pos_right hxy (by linarith) |>.trans_le
      (mul_le_mul_of_nonneg_left (by linarith) (by linarith))
  exact (mul_lt_mul_of_pos_right h1 (by linarith)).trans_le
    (mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg (by linarith) (by linarith)))

/-- A fixed prime coordinate turns shell primality into a semiprime placement test. -/
theorem fixed_prime_semiprime_iff {a x : ℕ} (ha : a.Prime) (hx : 2 ≤ x) :
    bigOmega (a*x)=2 ↔ x.Prime := by
  rw [bigOmega_mul_prime_gpf ha (by linarith)]
  constructor
  · exact fun h => bigOmega_eq_one_imp_prime hx (by linarith)
  · intro h
    rw [bigOmega_prime_eq_one h]

end
end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.LegendreDoubleLargeCofactorAndFirstStrikeBridge
