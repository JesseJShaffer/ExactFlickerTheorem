module

public import Goldbach.Research.CubicRSC.NestingDollRSC
public import Goldbach.Research.CubicRSC.OperationalBlockSums
public import Topologies.GeometricTopologies

set_option autoImplicit false

namespace ExactFlickerTheorem.Research.CubicRSCTrapezoidGrammar

@[expose] public section

open Finset Topologies.GeometricTopologies ExactSpecies.RSC_canonicalDefinitions

def shellSet (N : ℕ) := Ioc (N*N) (N*N + 2*N)
def unitShell (W N : ℕ) := (shellSet N).filter fun x => Nat.Coprime x W
def factorPairs (W N : ℕ) := (unitShell W N).biUnion properSplits
def encode (N : ℕ) (a : ℕ × ℕ) := ((a.2+a.1)/2-N, (a.2-a.1)/2)
def sides (N : ℕ) (b : ℕ × ℕ) := (N+b.1-b.2, N+b.1+b.2)
def area (N : ℕ) (b : ℕ × ℕ) := (N+b.1)^2 - b.2^2
def trapezoidPairs (W N : ℕ) := (factorPairs W N).image (encode N)
def trapezoid_hitCount (W N x : ℕ) :=
  ((trapezoidPairs W N).filter fun b => area N b = x).card

variable {W N x : ℕ} {a b : ℕ × ℕ}

theorem shell_bounds (hx : x ∈ shellSet N) : 2 ≤ x ∧ ∀ t, t*t ≠ x := by
  obtain ⟨hl,hu⟩ := mem_Ioc.mp hx
  refine ⟨by nlinarith, fun t he => ?_⟩
  have ht : N < t := lt_of_mul_self_lt_mul_self (by linarith)
  nlinarith

theorem mem_factorPairs : a ∈ factorPairs W N ↔
    a.1*a.2 ∈ unitShell W N ∧ 1 < a.1 ∧ a.1 < a.2 := by
  simp only [factorPairs, mem_biUnion, mem_properSplits]
  exact ⟨fun ⟨_,hx,he,h⟩ => ⟨he.symm ▸ hx,h⟩, fun ⟨hx,h⟩ => ⟨_,hx,rfl,h⟩⟩

theorem encode_read (hW : 2 ∣ W) (ha : a ∈ factorPairs W N) :
    sides N (encode N a) = a ∧ area N (encode N a) = a.1*a.2 ∧
    1 ≤ (encode N a).1 ∧ 1 ≤ (encode N a).2 := by
  obtain ⟨hx,h1,h2⟩ := mem_factorPairs.mp ha
  obtain ⟨hs,hc⟩ := mem_filter.mp hx
  obtain ⟨hd,hu⟩ := Nat.coprime_mul_iff_left.mp hc
  obtain ⟨ha',hl,hr⟩ := odd_mul_eq_trapezoidSum (Nat.coprime_two_right.mp (hd.of_dvd_right hW))
    (Nat.coprime_two_right.mp (hu.of_dvd_right hW)) h2.le
  let y := (a.2-a.1)/2
  let M := (a.2+a.1)/2
  have hy : y ≤ M := Nat.div_le_div_right (by linarith [Nat.sub_le a.2 a.1])
  have ht : a.1*a.2 + y*y = M*M := ha' ▸ trapezoidSum_eq_sq_diff hy
  have hm : N < M := lt_of_mul_self_lt_mul_self (by nlinarith [(mem_Ioc.mp hs).1])
  change (N+(M-N)-y,N+(M-N)+y) = a ∧ (N+(M-N))^2-y^2 = a.1*a.2 ∧ 1 ≤ M-N ∧ 1 ≤ y
  have hy' : 1 ≤ y := by
    change M-y = _ at hl
    change M+y = _ at hr
    linarith [Nat.sub_add_cancel hy]
  rw [Nat.add_sub_of_le hm.le, hl, hr, sq, sq, ← ht, Nat.add_sub_cancel]
  exact ⟨rfl,rfl, Nat.sub_pos_of_lt hm, hy'⟩

theorem sides_read (hW : 2 ∣ W) (hb : b ∈ trapezoidPairs W N) :
    sides N b ∈ factorPairs W N ∧ encode N (sides N b) = b ∧
    area N b = (sides N b).1 * (sides N b).2 ∧ 1 ≤ b.1 ∧ 1 ≤ b.2 := by
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hb
  obtain ⟨he,hx,hd,hy⟩ := encode_read hW ha
  rw [he]
  exact ⟨ha,rfl,hx,hd,hy⟩

theorem trapezoid_factor_bijection (W N : ℕ) (hW : 2 ∣ W) (_hN : 1 ≤ N) :
    (trapezoidPairs W N).card = (factorPairs W N).card :=
  card_bij' (fun b _ => sides N b) (fun a _ => encode N a)
    (fun _ hb => (sides_read hW hb).1) (fun _ ha => mem_image_of_mem _ ha)
    (fun _ hb => (sides_read hW hb).2.1) (fun _ ha => (encode_read hW ha).1)

theorem mem_trapezoid (hW : 2 ∣ W) {d y : ℕ} : (d,y) ∈ trapezoidPairs W N ↔
    1 ≤ d ∧ 1 ≤ y ∧ 1 < N+d-y ∧ 2*N*(d-1)+d*d ≤ y*y ∧ y*y < 2*N*d+d*d ∧
    (N+d-y).Coprime W ∧ (N+d+y).Coprime W := by
  constructor
  · intro h
    obtain ⟨ha,_,_,hd,hy⟩ := sides_read hW h
    change 1 ≤ d at hd
    obtain ⟨hx,h1,_⟩ := mem_factorPairs.mp ha
    change 1 < N+d-y at h1
    obtain ⟨⟨hl,hu⟩,hp⟩ : (N*N < (N+d-y)*(N+d+y) ∧ (N+d-y)*(N+d+y) ≤ N*N+2*N) ∧
      (N+d-y).Coprime W ∧ (N+d+y).Coprime W :=
      ⟨mem_Ioc.mp (mem_filter.mp hx).1, Nat.coprime_mul_iff_left.mp (mem_filter.mp hx).2⟩
    have he := Nat.sub_add_cancel (show y ≤ N+d by exact (Nat.lt_of_sub_pos (by linarith : 0 < N+d-y)).le)
    refine ⟨hd,hy,h1,?_,?_,hp⟩ <;> nlinarith [Nat.sub_add_cancel hd,
      congrArg (fun k => k*N) (Nat.sub_add_cancel hd), congrArg (fun k => k*(N+d+y)) he]
  · rintro ⟨hd,hy,h1,hl,hu,hp⟩
    have he := Nat.sub_add_cancel (Nat.lt_of_sub_pos (by linarith : 0 < N+d-y)).le
    refine mem_image.mpr ⟨(N+d-y,N+d+y),mem_factorPairs.mpr ⟨mem_filter.mpr
      ⟨mem_Ioc.mpr ⟨?_,?_⟩,Nat.coprime_mul_iff_left.mpr hp⟩,h1,?_⟩,?_⟩
    · dsimp; nlinarith [congrArg (fun k => k*(N+d+y)) he]
    · dsimp; nlinarith [congrArg (fun k => k*N) (Nat.sub_add_cancel hd),
        congrArg (fun k => k*(N+d+y)) he]
    · dsimp; linarith
    · simp only [encode]
      rw [Nat.div_eq_of_eq_mul_right (k := N+d) (by norm_num : 0 < 2) (by linarith),
        Nat.div_eq_of_eq_mul_right (k := y) (by norm_num : 0 < 2)
          (Nat.sub_eq_of_eq_add (by linarith)), Nat.add_sub_cancel_left]

theorem hit_read (hW : 2 ∣ W) (hx : x ∈ unitShell W N) :
    2 * (trapezoid_hitCount W N x + 1) = x.divisors.card := by
  obtain ⟨h2,hn⟩ := shell_bounds (mem_filter.mp hx).1
  rw [← twice_properSplits h2 hn]
  suffices h : trapezoid_hitCount W N x = (properSplits x).card by rw [h]
  have ha (a) (h : a ∈ properSplits x) : a ∈ factorPairs W N := mem_biUnion.mpr ⟨x,hx,h⟩
  refine card_bij' (fun b _ => sides N b) (fun a _ => encode N a) ?_ ?_
    (fun _ h => (sides_read hW (mem_filter.mp h).1).2.1) (fun a h => (encode_read hW (ha a h)).1)
  · intro b h
    obtain ⟨hb,he⟩ := mem_filter.mp h
    obtain ⟨hf,_,hr,_⟩ := sides_read hW hb
    exact mem_properSplits.mpr ⟨hr.symm.trans he,(mem_factorPairs.mp hf).2⟩
  · intro a h
    exact mem_filter.mpr ⟨mem_image_of_mem _ (ha a h),
      (encode_read hW (ha a h)).2.1.trans (mem_properSplits.mp h).1⟩

theorem hitCount_eq_zero_iff_prime (hW : 2 ∣ W) (hx : x ∈ unitShell W N) :
    trapezoid_hitCount W N x = 0 ↔ x.Prime := by
  rw [← divisor_count_two_iff (shell_bounds (mem_filter.mp hx).1).1, ← hit_read hW hx]
  constructor <;> intro h <;> linarith

theorem hitCount_eq_one_iff_semiprime_or_primeCube (hW : 2 ∣ W) (hx : x ∈ unitShell W N) :
    trapezoid_hitCount W N x = 1 ↔ IsPurePk 2 x ∨ ∃ p : ℕ, p.Prime ∧ x = p^3 := by
  obtain ⟨h2,hn⟩ := shell_bounds (mem_filter.mp hx).1
  rw [← divisor_count_four_iff h2 hn, ← hit_read hW hx]
  constructor <;> intro h <;> linarith

theorem distinct_P3_hitCount_eq_three {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) (hW : 2 ∣ W) (hx : p*q*r ∈ unitShell W N) :
    trapezoid_hitCount W N (p*q*r) = 3 := by
  linarith [hit_read hW hx, triple_divisor_count hp hq hr hpq hpr hqr]

theorem pSq_q_hitCount_eq_two {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (h : p ≠ q)
    (hW : 2 ∣ W) (hx : p^2*q ∈ unitShell W N) : trapezoid_hitCount W N (p^2*q) = 2 := by
  linarith [hit_read hW hx, repeated_divisor_count hp hq h]

theorem card_primeCubes_in_shell_le_one (N : ℕ) :
    ((shellSet N).filter fun x => ((Icc 2 x).filter fun p => Nat.Prime p ∧ x = p^3).Nonempty).card ≤ 1 := by
  have no (p q : ℕ) (h : p^3 ∈ shellSet N) (h' : q^3 ∈ shellSet N) (hlt : p < q) : False := by
    have hl := (mem_Ioc.mp h).1
    have hp : 1 ≤ p := by by_contra! e; nlinarith [Nat.pow_le_pow_left (show p ≤ 0 by linarith) 3]
    have hh : N < p*p := lt_of_mul_self_lt_mul_self (by
      nlinarith [Nat.mul_le_mul_left (p^3) hp])
    nlinarith [(mem_Ioc.mp h').2, Nat.pow_le_pow_left (show p+1 ≤ q from hlt) 3]
  apply card_le_one.mpr
  simp only [mem_filter, Finset.Nonempty]
  rintro _ ⟨h,p,_,_,rfl⟩ _ ⟨h',q,_,_,rfl⟩
  rw [le_antisymm (le_of_not_gt (no q p h' h)) (le_of_not_gt (no p q h h'))]

theorem shell_prime_trapezoid_conservation (W N : ℕ) (hW : 2 ∣ W) (_hN : 1 ≤ N) :
    ((unitShell W N).filter Nat.Prime).card + (trapezoidPairs W N).card =
      (unitShell W N).card + ∑ x ∈ unitShell W N, (trapezoid_hitCount W N x - 1) := by
  have h : Set.MapsTo (area N) (trapezoidPairs W N) (unitShell W N) := by
    intro b hb
    obtain ⟨ha,_,he,_⟩ := sides_read hW hb
    rw [he]
    exact (mem_factorPairs.mp ha).1
  have h1 : (unitShell W N).card = ∑ _x ∈ unitShell W N, 1 := by simp
  rw [card_filter, card_eq_sum_card_fiberwise h, h1, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun x hx => ?_
  change (if x.Prime then 1 else 0) + trapezoid_hitCount W N x = _
  by_cases hp : x.Prime
  · simp [hp, (hitCount_eq_zero_iff_prime hW hx).mpr hp]
  rw [ite_eq_right hp, zero_add, Nat.add_sub_of_le (Nat.pos_of_ne_zero
    (mt (hitCount_eq_zero_iff_prime hW hx).mp hp))]

theorem coordinate_min {c : ℕ × ℕ} (hb : 1 < N+b.1-b.2) (hc : 1 < N+c.1-c.2)
    (hv : (N+b.1-b.2)*(N+b.1+b.2) = (N+c.1-c.2)*(N+c.1+c.2))
    (hm : N+c.1-c.2 ≤ N+b.1-b.2) : b.2 ≤ c.2 ∧ b.1 ≤ c.1 := by
  have ec := Nat.sub_add_cancel (Nat.lt_of_sub_pos (by linarith : 0 < N+c.1-c.2)).le
  have eb := Nat.sub_add_cancel (Nat.lt_of_sub_pos (by linarith : 0 < N+b.1-b.2)).le
  have hbc : N+b.1+b.2 ≤ N+c.1+c.2 :=
    Nat.le_of_mul_le_mul_left (hv.le.trans (Nat.mul_le_mul_right _ hm)) (by linarith)
  have hy : b.2 ≤ c.2 := by linarith
  refine ⟨hy, ?_⟩
  nlinarith only [hv, Nat.pow_le_pow_left hy 2, congrArg (fun a => a*(N+b.1+b.2)) eb,
    congrArg (fun a => a*(N+c.1+c.2)) ec]

/-- At every occupied address the chart selects a hit minimizing both coordinates. -/
theorem squaresProcession_is_minY_trapezoid (hW : 2 ∣ W) (hx : x ∈ unitShell W N)
    (hc : ¬ x.Prime) :
    ∃ b ∈ trapezoidPairs W N, area N b = x ∧ squaresProcessionChart x = (x,sides N b) ∧
      ∀ c ∈ trapezoidPairs W N, area N c = x → b.2 ≤ c.2 ∧ b.1 ≤ c.1 := by
  obtain ⟨h2,hn⟩ := shell_bounds (mem_filter.mp hx).1
  obtain ⟨_,_,hle,he,hmax⟩ := c06_squareYV4_greatest_le_sqrt h2
  have maximal (d u : ℕ) (hd : 1 < d) (hu : d ≤ u) (hp : d*u = x) : d ≤ squareYV4 x := by
    apply hmax d (by linarith) ⟨u,hp.symm⟩
    have h := (Topologies.Domains.NaturalNumbers.isqrtExec_spec x).2
    by_contra! hlt
    nlinarith [Nat.mul_le_mul (show Topologies.Domains.NaturalNumbers.isqrtExec x + 1 ≤ d from hlt)
      (show Topologies.Domains.NaturalNumbers.isqrtExec x + 1 ≤ u from hlt.trans_le hu)]
  have hmin := (Nat.minFac_prime (show x ≠ 1 by linarith)).one_lt
  have h1 := hmin.trans_le (maximal _ _ hmin (Nat.minFac_le_div (by linarith) hc)
    (Nat.mul_div_cancel' (Nat.minFac_dvd x)))
  have hlt := lt_of_le_of_ne hle (fun e => hn _ (by rw [e] at he; exact he))
  have ha : (squareYV4 x,squareZV4 x) ∈ factorPairs W N :=
    mem_factorPairs.mpr ⟨show squareYV4 x * squareZV4 x ∈ _ by rw [he]; exact hx,h1,hlt⟩
  obtain ⟨hs,hh,_,_⟩ := encode_read hW ha
  let b := encode N (squareYV4 x,squareZV4 x)
  have hb := mem_image_of_mem (encode N) ha
  refine ⟨b,hb,hh.trans he,by unfold b; rw [hs]; rfl,?_⟩
  intro c hmc hcx
  obtain ⟨hf,_,hv,_,_⟩ := sides_read hW hmc
  have hu := (mem_factorPairs.mp hf).2
  have hm := maximal _ _ hu.1 hu.2.le (hv.symm.trans hcx)
  refine coordinate_min (N := N) (c := c) (b := b) ?_ hu.1 ?_ ?_
  · exact (mem_factorPairs.mp (sides_read hW (show b ∈ trapezoidPairs W N from hb)).1).2.1
  · change (sides N b).1 * (sides N b).2 = (sides N c).1 * (sides N c).2
    rw [show sides N b = _ from hs, ← hv, hcx]
    exact he
  · change (sides N c).1 ≤ (sides N b).1
    rw [show sides N b = _ from hs]
    exact hm


end

end ExactFlickerTheorem.Research.CubicRSCTrapezoidGrammar
