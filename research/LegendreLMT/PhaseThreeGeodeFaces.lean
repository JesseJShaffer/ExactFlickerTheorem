module

public import JointPrefixEnvelope

namespace ExactFlickerTheorem.Goldbach.Research.PairedContinuation.LegendreLMT

open LegendreHeadAlignedPulseAndPhaseFreeWideBridge (headClearPred)
open Topologies.Domains.ExactExponentDomains_PrimeEx
  (bigOmega primeDivisorSupport mem_primeDivisorSupport_iff eDepthExec eDepthExec_spec)

set_option autoImplicit false
@[expose] public section

/-- A prime-free gap between the head and its next prime upgrades the proper
head screen to the actual fourth-root source frontier. -/
theorem fourth_root_next_prime_clear {x z u : ℕ}
    (clear : headClearPred z x) (zu : z < u)
    (next : ∀ p : ℕ, p.Prime → z < p → p < u → False) :
    headClearPred (u-1) x := by
  intro p prime bound hit
  by_cases small : p ≤ z
  · exact clear p prime small hit
  · have above : z < p := lt_of_not_ge small
    have below : p < u := by
      have : 0 < u := lt_of_le_of_lt (Nat.zero_le z) zu
      have : u-1+1=u := Nat.sub_add_cancel this
      linarith
    exact next p prime above below

/-- Every surviving row has fewer than four prime factors, with multiplicity.
The actual next-prime cutoff is essential when the fourth root is composite. -/
theorem fourth_root_head_depth {x B z u : ℕ} (hx : 1 ≤ x) (hB : x ≤ B)
    (zu : z < u) (next : ∀ p : ℕ, p.Prime → z < p → p < u → False)
    (clear : headClearPred z x) (window : B < u^4) : bigOmega x < 4 := by
  have nextClear := fourth_root_next_prime_clear clear zu next
  have upos : 0 < u := lt_of_le_of_lt (Nat.zero_le z) zu
  have step : u-1+1=u := Nat.sub_add_cancel upos
  have bound := (common_cutoff_residual_allK hx hB (by simp : 1*x=x)
    nextClear (show B < (u-1+1)^4 by simpa only [step] using window)).1
  exact bound

/-- The fourth-power horizon puts every factor of a triprime below the
product of its other two factors. This is proper square onset. -/
theorem quartic_triprime_proper {u a b c : ℕ}
    (hu : 0 < u) (ha : u ≤ a) (hb : u ≤ b) (hc : u ≤ c)
    (short : a*b*c < u^4) :
    a*a ≤ a*b*c ∧ b*b ≤ a*b*c ∧ c*c ≤ a*b*c := by
  have squareAB : u*u ≤ a*b := Nat.mul_le_mul ha hb
  have squareAC : u*u ≤ a*c := Nat.mul_le_mul ha hc
  have squareBC : u*u ≤ b*c := Nat.mul_le_mul hb hc
  have aPos : 0 < a := lt_of_lt_of_le hu ha
  have bPos : 0 < b := lt_of_lt_of_le hu hb
  have cPos : 0 < c := lt_of_lt_of_le hu hc
  have aa : a ≤ b*c := by
    by_contra! h
    have uaa : u*u < a := lt_of_le_of_lt squareBC h
    have lower := Nat.mul_le_mul squareAB (Nat.le_of_lt uaa)
    nlinarith [lower]
  have bb : b ≤ a*c := by
    by_contra! h
    have ubb : u*u < b := lt_of_le_of_lt squareAC h
    have lower := Nat.mul_le_mul squareAB (Nat.le_of_lt ubb)
    nlinarith [lower]
  have cc : c ≤ a*b := by
    by_contra! h
    have ucc : u*u < c := lt_of_le_of_lt squareAB h
    have lower := Nat.mul_le_mul squareAB (Nat.le_of_lt ucc)
    nlinarith [lower]
  constructor
  · nlinarith [Nat.mul_le_mul_left a aa]
  constructor
  · nlinarith [Nat.mul_le_mul_left b bb]
  · nlinarith [Nat.mul_le_mul_left c cc]

/-- Actual proper source addresses are read from the native prime-divisor
support, retaining the physical square-onset test. -/
def actualProperSources (x : ℕ) : Finset ℕ :=
  (primeDivisorSupport x).filter (fun p => p*p ≤ x)

theorem mem_actualProperSources_iff {x p : ℕ} (hx : 1 ≤ x) :
    p ∈ actualProperSources x ↔ p.Prime ∧ p*p ≤ x ∧ p ∣ x := by
  rw [actualProperSources, Finset.mem_filter, mem_primeDivisorSupport_iff hx]
  tauto

theorem actualProperSources_empty_iff_prime {x : ℕ} (hx : 2 ≤ x) :
    actualProperSources x = ∅ ↔ x.Prime := by
  have h1 : 1 ≤ x := by linarith
  constructor
  · intro empty
    by_contra composite
    obtain ⟨p,pr,root,hit⟩ := (cofactor_first_strike_iff hx).mpr composite
    have proper : p ∈ actualProperSources x :=
      (mem_actualProperSources_iff h1).mpr ⟨pr, Nat.le_sqrt.mp root, hit⟩
    rw [empty] at proper
    simp at proper
  · intro prime
    ext p
    constructor
    · intro hit
      obtain ⟨pp,proper,dvd⟩ := (mem_actualProperSources_iff h1).mp hit
      have eq : p=x := (Nat.prime_dvd_prime_iff_eq pp prime).mp dvd
      subst p
      nlinarith [prime.two_le]
    · intro hit
      simp at hit

theorem actualProperSources_card_le_bigOmega {x : ℕ} (hx : 1 ≤ x) :
    (actualProperSources x).card ≤ bigOmega x := by
  have subset : (actualProperSources x).card ≤ (primeDivisorSupport x).card :=
    Finset.card_filter_le _ _
  apply subset.trans
  calc
    (primeDivisorSupport x).card = ∑ _ ∈ primeDivisorSupport x, (1 : ℕ) := by simp
    _ ≤ bigOmega x := by
      unfold bigOmega
      apply Finset.sum_le_sum
      intro p hp
      obtain ⟨pr,dvd⟩ := (mem_primeDivisorSupport_iff hx).mp hp
      have nonzero : eDepthExec x p ≠ 0 := by
        intro zero
        exact (eDepthExec_spec hx pr.two_le).2
          (by simpa only [zero, zero_add, pow_one] using dvd)
      exact Nat.pos_of_ne_zero nonzero

theorem fourth_root_actual_rank_le_three {x B z u : ℕ}
    (hx : 2 ≤ x) (hB : x ≤ B) (zu : z<u)
    (next : ∀ p : ℕ, p.Prime → z<p → p<u → False)
    (clear : headClearPred z x) (window : B<u^4) :
    (actualProperSources x).card ≤ 3 := by
  have depth := fourth_root_head_depth (by linarith : 1≤x) hB zu next clear window
  exact (actualProperSources_card_le_bigOmega (by linarith : 1≤x)).trans
    (Nat.le_of_lt_succ depth)

/-- A three-factor row below the fourth-power frontier has exactly the
distinct prime factors as proper square-onset owners. -/
theorem actualProperSources_three_factors {u a b c : ℕ}
    (hu : 0<u) (pa : a.Prime) (pb : b.Prime) (pc : c.Prime)
    (ha : u≤a) (hb : u≤b) (hc : u≤c)
    (short : a*b*c<u^4) :
    actualProperSources (a*b*c) = {a,b,c} := by
  have proper := quartic_triprime_proper hu ha hb hc short
  have hx : 1 ≤ a*b*c := by nlinarith [pa.two_le, pb.two_le, pc.two_le]
  ext p
  constructor
  · intro hit
    obtain ⟨pp,_,dvd⟩ := (mem_actualProperSources_iff hx).mp hit
    have cases := (Nat.Prime.dvd_mul pp).mp dvd
    rcases cases with left | right
    · rcases (Nat.Prime.dvd_mul pp).mp left with left | right
      · have eq := (Nat.prime_dvd_prime_iff_eq pp pa).mp left
        simp [eq]
      · have eq := (Nat.prime_dvd_prime_iff_eq pp pb).mp right
        simp [eq]
    · have eq := (Nat.prime_dvd_prime_iff_eq pp pc).mp right
      simp [eq]
  · intro hit
    simp only [Finset.mem_insert, Finset.mem_singleton] at hit
    rcases hit with rfl | rfl | rfl
    · exact (mem_actualProperSources_iff hx).mpr
        ⟨pa,proper.1,⟨b*c,by ring⟩⟩
    · exact (mem_actualProperSources_iff hx).mpr
        ⟨pb,proper.2.1,⟨a*c,by ring⟩⟩
    · exact (mem_actualProperSources_iff hx).mpr
        ⟨pc,proper.2.2,⟨a*b,by ring⟩⟩

/-- Both a distinct semiprime and a prime square have one proper owner. -/
theorem actualProperSources_two_factors {p q : ℕ}
    (pp : p.Prime) (pq : q.Prime) (order : p≤q) :
    actualProperSources (p*q) = {p} := by
  have hx : 1≤p*q := by nlinarith [pp.two_le,pq.two_le]
  have pproper : p*p≤p*q := Nat.mul_le_mul_left p order
  ext r
  constructor
  · intro hit
    obtain ⟨pr,proper,dvd⟩ := (mem_actualProperSources_iff hx).mp hit
    rcases (Nat.Prime.dvd_mul pr).mp dvd with left | right
    · have eq := (Nat.prime_dvd_prime_iff_eq pr pp).mp left
      simp [eq]
    · have eq := (Nat.prime_dvd_prime_iff_eq pr pq).mp right
      subst r
      have reverse : q≤p := by
        have h := Nat.mul_le_mul_right q order
        nlinarith [pq.two_le]
      have same : p=q := Nat.le_antisymm order reverse
      simp [same]
  · intro hit
    have eq : r=p := by simpa using hit
    subst r
    exact (mem_actualProperSources_iff hx).mpr
      ⟨pp,pproper,⟨q,by ring⟩⟩

theorem actualProperSources_prime_cube {p : ℕ} (pp : p.Prime) :
    actualProperSources (p*p*p) = {p} := by
  have hx : 1≤p*p*p := by nlinarith [pp.two_le]
  have pproper : p*p≤p*p*p := by nlinarith [pp.two_le]
  ext r
  constructor
  · intro hit
    obtain ⟨pr,_,dvd⟩ := (mem_actualProperSources_iff hx).mp hit
    rcases (Nat.Prime.dvd_mul pr).mp dvd with left | right
    · rcases (Nat.Prime.dvd_mul pr).mp left with left | right
      · simp [(Nat.prime_dvd_prime_iff_eq pr pp).mp left]
      · simp [(Nat.prime_dvd_prime_iff_eq pr pp).mp right]
    · simp [(Nat.prime_dvd_prime_iff_eq pr pp).mp right]
  · intro hit
    have eq : r=p := by simpa using hit
    subst r
    exact (mem_actualProperSources_iff hx).mpr
      ⟨pp,pproper,⟨p*p,by ring⟩⟩

theorem actualProperSources_repeated_triprime_rank {u p r : ℕ}
    (hu : 0<u) (pp : p.Prime) (pr : r.Prime) (different : p≠r)
    (hp : u≤p) (hr : u≤r) (short : p*p*r<u^4) :
    (actualProperSources (p*p*r)).card = 2 := by
  rw [actualProperSources_three_factors hu pp pp pr hp hp hr short]
  simp [different]

theorem actualProperSources_squarefree_triprime_rank {u a b c : ℕ}
    (hu : 0<u) (pa : a.Prime) (pb : b.Prime) (pc : c.Prime)
    (hab : a≠b) (hac : a≠c) (hbc : b≠c)
    (ha : u≤a) (hb : u≤b) (hc : u≤c)
    (short : a*b*c<u^4) :
    (actualProperSources (a*b*c)).card = 3 := by
  rw [actualProperSources_three_factors hu pa pb pc ha hb hc short]
  simp [hab,hac,hbc]

/-- The four possible proper-owner ranks on a fourth-root-clear carrier. -/
def facePrimeFlag (h : ℕ) : ℕ := if h=0 then 1 else 0
def faceSquareFlag (h : ℕ) : ℕ := if h=2 then 1 else 0
def facePairMoment (h : ℕ) : ℕ := h*(h-1)/2

theorem fourth_root_face_row (h : ℕ) (cap : h ≤ 3) :
    3*facePrimeFlag h+3*h = 3+2*facePairMoment h+faceSquareFlag h := by
  interval_cases h <;> norm_num [facePrimeFlag, faceSquareFlag, facePairMoment] at *

/-- The face identity eliminates a third-moment *query*. Rank-three rows and
their physical triple intersections still exist. -/
theorem fourth_root_face_sum {α : Type*} (C : Finset α) (rank : α → ℕ)
    (cap : ∀ x ∈ C, rank x ≤ 3) :
    3*(∑ x ∈ C, facePrimeFlag (rank x)) + 3*(∑ x ∈ C, rank x) =
      3*C.card + 2*(∑ x ∈ C, facePairMoment (rank x)) +
        (∑ x ∈ C, faceSquareFlag (rank x)) := by
  have point :
      (∑ x ∈ C, (3*facePrimeFlag (rank x)+3*rank x)) =
      (∑ x ∈ C, (3+2*facePairMoment (rank x)+faceSquareFlag (rank x))) := by
    apply Finset.sum_congr rfl
    intro x hx
    exact fourth_root_face_row (rank x) (cap x hx)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_const, nsmul_eq_mul] at point
  nlinarith [point]

/-- The face identity on the native physical proper-source set, for every
head-clear finite window below the next-prime fourth-power boundary. -/
theorem fourth_root_actual_face_sum (C : Finset ℕ) (B z u : ℕ)
    (window : B<u^4) (zu : z<u)
    (next : ∀ p : ℕ, p.Prime → z<p → p<u → False)
    (carrier : ∀ x ∈ C, 2≤x ∧ x≤B ∧ headClearPred z x) :
    3*(∑ x ∈ C, facePrimeFlag (actualProperSources x).card) +
      3*(∑ x ∈ C, (actualProperSources x).card) =
      3*C.card +
      2*(∑ x ∈ C, facePairMoment (actualProperSources x).card) +
      (∑ x ∈ C, faceSquareFlag (actualProperSources x).card) := by
  exact fourth_root_face_sum C (fun x => (actualProperSources x).card)
    (fun x hx => fourth_root_actual_rank_le_three (carrier x hx).1
      (carrier x hx).2.1 zu next (carrier x hx).2.2 window)

/-- The two Saito physical windows have equal first two face moments but
different repeated-triprime and prime counts. -/
theorem equal_moment_square_face_separation :
    3*15+3*18=3*30+2*3+3 ∧
    3*14+3*18=3*30+2*3+0 ∧ 15 ≠ (14 : ℕ) := by norm_num

/-- A single physical square source has an exact quotient clip. -/
theorem physical_square_clip (L U p m : ℕ) (hp : 0 < p)
    (hit : p*p ∣ m) :
    L < m ∧ m ≤ U ↔ L/(p*p) < m/(p*p) ∧ m/(p*p) ≤ U/(p*p) := by
  have pp : 0 < p*p := Nat.mul_pos hp hp
  obtain ⟨t, rfl⟩ := hit
  simp only [Nat.mul_div_cancel_left _ pp]
  constructor
  · rintro ⟨lo,hi⟩
    exact ⟨Nat.div_lt_iff_lt_mul pp |>.mpr (by simpa only [mul_comm] using lo),
      Nat.le_div_iff_mul_le pp |>.mpr (by simpa only [mul_comm] using hi)⟩
  · rintro ⟨lo,hi⟩
    exact ⟨by simpa only [mul_comm] using (Nat.div_lt_iff_lt_mul pp).mp lo,
      by simpa only [mul_comm] using (Nat.le_div_iff_mul_le pp).mp hi⟩

/-- The small repeated-owner side has at most one more physical address
than the smooth shell length divided by its squared source. -/
theorem shell_square_source_count (N p : ℕ) (hp : 0 < p) :
    ((Finset.Ioc (N*N) (N*N+2*N)).filter (fun m => p*p ∣ m)).card ≤
      2*N/(p*p)+1 := by
  let d := p*p
  let S := (Finset.Ioc (N*N) (N*N+2*N)).filter (fun m => d ∣ m)
  let T := Finset.Ioc ((N*N)/d) ((N*N+2*N)/d)
  have pp : 0 < d := Nat.mul_pos hp hp
  have injection : S.card ≤ T.card := by
    apply Finset.card_le_card_of_injOn (fun m => m/d)
    · intro m hm
      obtain ⟨place,hit⟩ := Finset.mem_filter.mp hm
      exact Finset.mem_Ioc.mpr ((physical_square_clip (N*N) (N*N+2*N) p m hp hit).mp
        (Finset.mem_Ioc.mp place))
    · intro a ha b hb eq
      change a/d=b/d at eq
      have da : d*(a/d)=a := Nat.mul_div_cancel' (Finset.mem_filter.mp ha).2
      have db : d*(b/d)=b := Nat.mul_div_cancel' (Finset.mem_filter.mp hb).2
      calc
        a = d*(a/d) := da.symm
        _ = d*(b/d) := by rw [eq]
        _ = b := db
  have quotient : T.card = (N*N+2*N)/d-(N*N)/d := by
    simp only [T, Nat.card_Ioc]
  have ceiling := Nat.add_div_le_div_add_div_add_one (N*N) (2*N) d
  exact injection.trans (by
    rw [quotient]
    change (N*N+2*N)/d-(N*N)/d ≤ (2*N)/d+1
    apply Nat.sub_le_iff_le_add.mpr
    linarith)

/-- Sum the physical small-square source bound over any finite native source
bank, keeping overlap until the later species ledger. -/
theorem shell_small_square_bank_bound (N : ℕ) (P : Finset ℕ)
    (positive : ∀ p ∈ P, 0<p) :
    (∑ p ∈ P, ((Finset.Ioc (N*N) (N*N+2*N)).filter
      (fun m => p*p ∣ m)).card) ≤
      ∑ p ∈ P, (2*N/(p*p)+1) := by
  apply Finset.sum_le_sum
  intro p hp
  exact shell_square_source_count N p (positive p hp)

/-- Once the cofactor `t` is fixed, a square progression cannot place two
distinct roots inside one prescribed full shell. -/
theorem shell_fixed_cofactor_square_unique {N t p r : ℕ}
    (ht : 0 < t) (order : p < r)
    (first : N*N < p*p*t) (last : r*r*t ≤ N*N+2*N) : False := by
  have tp : N < t*p := by
    by_contra! small
    have one : p ≤ t*p := Nat.le_mul_of_pos_left p ht
    have pn : p ≤ N := one.trans small
    have bound := Nat.mul_le_mul small pn
    nlinarith [bound]
  have next : p+1 ≤ r := Nat.succ_le_of_lt order
  have squares := Nat.mul_le_mul next next
  have scaled := Nat.mul_le_mul_left t squares
  nlinarith [scaled]

/-- The MUR cubic face is an exact, weighted pointwise identity. -/
theorem mur_cubic_face_point (M r : ℤ) :
    (2*M)^3 = (M-r)^3+(M+r)^3+3*(2*M)*(M*M-r*r) := by ring

theorem mur_cubic_face_weighted (F : Finset ℤ) (w : ℤ → ℤ) (M E : ℤ)
    (mid : E=2*M) :
    E^3*(∑ r ∈ F, w r) =
      (∑ r ∈ F, w r*(M-r)^3)+
      (∑ r ∈ F, w r*(M+r)^3)+
      3*E*(∑ r ∈ F, w r*(M*M-r*r)) := by
  subst E
  simp only [Finset.mul_sum]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro r _
  nlinarith [mur_cubic_face_point M r]

theorem mur_cubic_face_unweighted (F : Finset ℤ) (M : ℤ) :
    (2*M)^3*F.card =
      (∑ r ∈ F, (M-r)^3)+(∑ r ∈ F, (M+r)^3)+
      3*(2*M)*(∑ r ∈ F, (M*M-r*r)) := by
  simpa using mur_cubic_face_weighted F (fun _ => 1) M (2*M) rfl

/-- The collapsed ternary Geode has second-degree coefficient 12. On two
address masks its mixed `uv` coefficient is exactly 24 times their overlap. -/
theorem ternary_geode_mixed_coefficient (u v A B : ℤ) :
    12*(u*A+v*B)^2 =
      12*u*u*A*A+24*u*v*A*B+12*v*v*B*B := by ring

/-- The uncollapsed binary/ternary recursion gives S₁=u+v and
S₂=2u²+5uv+3v². Its cubic recurrence factors through the degree-two
Geode with mixed coefficient 16. These are decoration multiplicities,
not extra physical addresses. -/
theorem mixed_geode_coefficient_sixteen (u v : ℤ) :
    u*(2*(2*u*u+5*u*v+3*v*v)+(u+v)^2) +
      v*(3*(2*u*u+5*u*v+3*v*v)+3*(u+v)^2) =
        (u+v)*(5*u*u+16*u*v+12*v*v) := by ring

end
end ExactFlickerTheorem.Goldbach.Research.PairedContinuation.LegendreLMT
