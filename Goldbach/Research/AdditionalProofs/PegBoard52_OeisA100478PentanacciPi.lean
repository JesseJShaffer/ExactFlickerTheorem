import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Peg Board Point #52 — OEIS A100478 (Pentanacci `π` Sequence Eventual Constancy)

Unconditional pure-discrete (pure `ℕ`, zero real or complex imports, zero PNT) Lean 4.36 proof matching upstream:
- `FormalConjectures/OEIS/100478.lean`:
  - `OeisA100478.a`
  - `OeisA100478.aGeneral`
  - `OeisA100478.conjecture` (Point #52)

Proof overview:
1. **Lower prime bounds (`1 ≤ x ≤ 65 ⇒ x < π(5x)` and `66 ≤ π(330)`):** A certified trial-division
   primality checker `isPrimeCheck` verifies all 66 primes `≤ 330` in strictly increasing order via
   kernel `rfl`, yielding `x < π(5x)` for `1 ≤ x ≤ 65` and `66 ≤ π(330)`.
2. **Upper prime bounds (`[0, 4572]`):** A depth-11 balanced binary-tree evaluator `countSpan` over
   the 19-prime sieve filter `notDivBySmall` (`p ≤ 67`) certifies `π(330) ≤ 66`, `π(335) ≤ 67`,
   `π(340) ≤ 68`, `π(345) ≤ 68`, `π(350) ≤ 70`, `π(355) ≤ 71`, `π(360) ≤ 72`, `5 * π(n) < n` for
   all `365 ≤ n ≤ 4572` across 24 monotonicity intervals, and `π(4572) ≤ 619`.
3. **All-scale primorial wheel tail (`n ≥ 4572 ⇒ 5 * π(n) < n`):** Five-level primorial
   telescoping `30030 → 2310 → 210 → 30 → 6` via `Nat.filter_coprime_Ico_eq_totient` proves
   `5 * π(k + L) ≤ 5 * π(k) + L + 1476` for all `k ≥ 13` and `L : ℕ`. At `k = 4572`,
   `5 * 619 + 1476 = 4571 < 4572`, establishing `5 * π(n) < n` for all `n ≥ 365`.
4. **Dynamical convergence:** Sliding-window max/min bounds force `aGeneral v n ∈ [66, 72]`
   eventually, where `winMax` becomes non-increasing and stabilizes at some `M ∈ [66, 72]`.
   At the first hit `aGeneral v n₀ = M` with `n₀ ≥ k₃ + 5`, the 5-term sliding sum is
   non-decreasing forever, locking `aGeneral v n = M` for all `n ≥ n₀`. Finally `π(345) ≤ 68`
   excludes `M = 69`, yielding `M ∈ {66, 67, 68, 70, 71, 72}`.
-/

namespace OeisA100478

open scoped Nat.Prime

/--
The primary defining sequence `a`.
Pentanacci $\pi$ sequence: $a(1)=a(2)=a(3)=a(4)=a(5)=1$;
for $n>5$, $a(n) = \pi(\sum_{j=1}^5 a(n-j))$ where $\pi = A000720$.
-/
noncomputable def a (n : ℕ) : ℕ :=
  match n with
  | 0 => 1
  | 1 => 1
  | 2 => 1
  | 3 => 1
  | 4 => 1
  | i + 5 =>
    let sumTerms := a (i + 4) + a (i + 3) + a (i + 2) + a (i + 1) + a i
    π sumTerms

/--
A general sequence defined by the Pentanacci $\pi$ recurrence, starting with arbitrary initial
values $v: \text{Fin } 5 \to \mathbb{N}$.
-/
noncomputable def aGeneral (v : Fin 5 → ℕ) (n : ℕ) : ℕ :=
  match n with
  | 0 => v 0
  | 1 => v 1
  | 2 => v 2
  | 3 => v 3
  | 4 => v 4
  | i + 5 =>
    let sumTerms :=
      aGeneral v (i + 4) + aGeneral v (i + 3) + aGeneral v (i + 2) + aGeneral v (i + 1) +
        aGeneral v i
    π sumTerms

section CertifiedPrimalityAndLowerBounds

private lemma lt_of_blt_true {a b : ℕ} (h : Nat.blt a b = true) : a < b :=
  Nat.le_of_ble_eq_true h

/-- Trial-division loop checking that no `k ∈ [d, d + fuel)` with `k * k ≤ p` divides `p`. -/
private def noDivisorsFrom (p d : ℕ) : ℕ → Bool
  | 0 => true
  | fuel + 1 =>
    if Nat.blt p (d * d) then true
    else if Nat.beq (p % d) 0 then false
    else noDivisorsFrom p (d + 1) fuel

private lemma noDivisorsFrom_sound {p d fuel : ℕ}
    (h : noDivisorsFrom p d fuel = true) :
    ∀ k : ℕ, d ≤ k → k < d + fuel → k * k ≤ p → ¬ (k ∣ p) := by
  induction fuel generalizing d with
  | zero =>
    intro k hdk hlt; linarith
  | succ fuel ih =>
    intro k hdk hlt hsq hdvd
    unfold noDivisorsFrom at h
    by_cases h1 : Nat.blt p (d * d) = true
    · have hlt_sq : p < d * d := lt_of_blt_true h1
      have hle : d * d ≤ k * k := Nat.mul_le_mul hdk hdk
      linarith
    · rw [Bool.eq_false_iff.mpr h1] at h
      by_cases h2 : Nat.beq (p % d) 0 = true
      · rw [h2] at h; cases h
      · rw [Bool.eq_false_iff.mpr h2] at h
        rcases eq_or_lt_of_le hdk with rfl | hdk'
        · exact h2 (Nat.beq_eq.mpr (Nat.mod_eq_zero_of_dvd hdvd))
        · exact ih h k hdk' (by linarith) hsq hdvd

private def isPrimeCheck (p : ℕ) : Bool :=
  Nat.ble 2 p && noDivisorsFrom p 2 p

private lemma isPrime_of_check {p : ℕ} (h : isPrimeCheck p = true) : p.Prime := by
  unfold isPrimeCheck at h
  have h2 : 2 ≤ p := Nat.le_of_ble_eq_true (Bool.and_eq_true_iff.mp h).1
  have hnd : noDivisorsFrom p 2 p = true := (Bool.and_eq_true_iff.mp h).2
  by_contra hnot
  have hne1 : p ≠ 1 := by linarith
  let q := p.minFac
  have hq_ge : 2 ≤ q := (Nat.minFac_prime hne1).two_le
  have hq_sq : q * q ≤ p := by
    have := Nat.minFac_sq_le_self (by linarith) hnot
    simpa only [sq] using this
  have hq_lt : q < 2 + p := by
    have : q ≤ p := Nat.minFac_le (by linarith)
    linarith
  exact noDivisorsFrom_sound hnd q hq_ge hq_lt hq_sq (Nat.minFac_dvd p)

private def isStrictInc : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: t => Nat.blt a b && isStrictInc (b :: t)

private lemma pairwise_lt_of_isStrictInc : ∀ L : List ℕ, isStrictInc L = true → L.Pairwise (· < ·)
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | a :: b :: t, h => by
    unfold isStrictInc at h
    have hab : a < b := lt_of_blt_true (Bool.and_eq_true_iff.mp h).1
    have hrest : (b :: t).Pairwise (· < ·) :=
      pairwise_lt_of_isStrictInc (b :: t) (Bool.and_eq_true_iff.mp h).2
    refine List.pairwise_cons.mpr ⟨?_, hrest⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hxt
    · exact hab
    · exact lt_trans hab ((List.pairwise_cons.mp hrest).1 x hxt)

/-- All 66 primes `≤ 330` in strictly increasing order. -/
private def primesUpTo330 : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79,
   83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173,
   179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269,
   271, 277, 281, 283, 293, 307, 311, 313, 317]

private lemma primesUpTo330_all_prime : ∀ p ∈ primesUpTo330, p.Prime := by
  have hall : primesUpTo330.all isPrimeCheck = true := rfl
  intro p hp
  exact isPrime_of_check (List.all_eq_true.mp hall p hp)

private lemma primesUpTo330_nodup : primesUpTo330.Nodup :=
  (pairwise_lt_of_isStrictInc primesUpTo330 rfl).imp (fun h => ne_of_lt h)

private def countListLe (L : List ℕ) (N : ℕ) : ℕ :=
  (L.filter (fun p => Nat.ble p N)).length

private lemma countListLe_le_primeCounting (N : ℕ) :
    countListLe primesUpTo330 N ≤ π N := by
  rw [← Nat.primesLE_card_eq_primeCounting]
  let L' := primesUpTo330.filter (fun p => Nat.ble p N)
  have hnodup : L'.Nodup := primesUpTo330_nodup.filter _
  have hsub : L'.toFinset ⊆ Nat.primesLE N := by
    intro p hp
    rcases List.mem_filter.mp (List.mem_toFinset.mp hp) with ⟨hpL, hpN⟩
    exact Nat.mem_primesLE.mpr ⟨Nat.le_of_ble_eq_true hpN, primesUpTo330_all_prime p hpL⟩
  calc countListLe primesUpTo330 N = L'.length := rfl
    _ = L'.toFinset.card := (List.toFinset_card_of_nodup hnodup).symm
    _ ≤ (Nat.primesLE N).card := Finset.card_le_card hsub

private def checkLowerRange (x : ℕ) : ℕ → Bool
  | 0 => true
  | len + 1 => Nat.blt x (countListLe primesUpTo330 (5 * x)) && checkLowerRange (x + 1) len

private lemma checkLowerRange_sound {x len : ℕ} (h : checkLowerRange x len = true) :
    ∀ k : ℕ, x ≤ k → k < x + len → k < π (5 * k) := by
  induction len generalizing x with
  | zero =>
    intro k h1 h2; linarith
  | succ len ih =>
    unfold checkLowerRange at h
    have hx : x < countListLe primesUpTo330 (5 * x) :=
      lt_of_blt_true (Bool.and_eq_true_iff.mp h).1
    have hrest := (Bool.and_eq_true_iff.mp h).2
    intro k h1 h2
    rcases eq_or_lt_of_le h1 with rfl | hlt
    · exact lt_of_lt_of_le hx (countListLe_le_primeCounting (5 * x))
    · exact ih hrest k hlt (by linarith)

private lemma lt_primeCounting_five_mul {x : ℕ} (hx1 : 1 ≤ x) (hx65 : x ≤ 65) :
    x < π (5 * x) :=
  checkLowerRange_sound (rfl : checkLowerRange 1 65 = true) x hx1 (by linarith)

private lemma le_primeCounting_330 : 66 ≤ π 330 := by
  have h66 : countListLe primesUpTo330 330 = 66 := rfl
  rw [← h66]
  exact countListLe_le_primeCounting 330

private lemma three_le_primeCounting_five : 3 ≤ π 5 := by
  have h3 : countListLe primesUpTo330 5 = 3 := rfl
  rw [← h3]
  exact countListLe_le_primeCounting 5

end CertifiedPrimalityAndLowerBounds

section CertifiedUpperBoundsAndPrimorialWheel

private def passesMod (m p : ℕ) : Bool :=
  Nat.beq m p || !Nat.beq (m % p) 0

/-- Fast 19-prime trial-division filter (`p ≤ 67`) using pure kernel `Nat` primitives. -/
private def notDivBySmall (m : ℕ) : Bool :=
  Nat.ble 2 m &&
  passesMod m 2 && passesMod m 3 && passesMod m 5 && passesMod m 7 &&
  passesMod m 11 && passesMod m 13 && passesMod m 17 && passesMod m 19 &&
  passesMod m 23 && passesMod m 29 && passesMod m 31 && passesMod m 37 &&
  passesMod m 41 && passesMod m 43 && passesMod m 47 && passesMod m 53 &&
  passesMod m 59 && passesMod m 61 && passesMod m 67

private lemma passesMod_of_prime {m p : ℕ} (hm : m.Prime) (hp : 2 ≤ p) :
    passesMod m p = true := by
  unfold passesMod
  rcases em (m = p) with rfl | hne
  · rw [Nat.beq_eq.mpr rfl]; rfl
  · have hndvd : ¬ (p ∣ m) := by
      intro hdvd
      rcases hm.eq_one_or_self_of_dvd p hdvd with h1 | hself
      · linarith
      · exact hne hself.symm
    have hmod : m % p ≠ 0 := fun h0 => hndvd (Nat.dvd_of_mod_eq_zero h0)
    have hbeq : Nat.beq (m % p) 0 = false :=
      Bool.eq_false_iff.mpr (fun ht => hmod (Nat.beq_eq.mp ht))
    rw [hbeq]; simp

private lemma notDivBySmall_of_prime {m : ℕ} (hm : m.Prime) : notDivBySmall m = true := by
  unfold notDivBySmall
  have h2 : Nat.ble 2 m = true := Nat.ble_eq_true_of_le hm.two_le
  simp only [Bool.and_eq_true, h2, true_and]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨passesMod_of_prime hm (by norm_num),
    passesMod_of_prime hm (by norm_num)⟩, passesMod_of_prime hm (by norm_num)⟩,
    passesMod_of_prime hm (by norm_num)⟩, passesMod_of_prime hm (by norm_num)⟩,
    passesMod_of_prime hm (by norm_num)⟩, passesMod_of_prime hm (by norm_num)⟩,
    passesMod_of_prime hm (by norm_num)⟩, passesMod_of_prime hm (by norm_num)⟩,
    passesMod_of_prime hm (by norm_num)⟩, passesMod_of_prime hm (by norm_num)⟩,
    passesMod_of_prime hm (by norm_num)⟩, passesMod_of_prime hm (by norm_num)⟩,
    passesMod_of_prime hm (by norm_num)⟩, passesMod_of_prime hm (by norm_num)⟩,
    passesMod_of_prime hm (by norm_num)⟩, passesMod_of_prime hm (by norm_num)⟩,
    passesMod_of_prime hm (by norm_num)⟩, passesMod_of_prime hm (by norm_num)⟩

/-- Balanced binary-tree counter of `notDivBySmall` on `[a, a + len)` with depth at most `d`. -/
private def countSpan : ℕ → ℕ → ℕ → ℕ
  | 0, a, len => if Nat.beq len 0 then 0 else if notDivBySmall a then 1 else 0
  | d + 1, a, len =>
    if Nat.ble len 1 then
      if Nat.beq len 0 then 0 else if notDivBySmall a then 1 else 0
    else
      let h := len / 2
      countSpan d a h + countSpan d (a + h) (len - h)

private lemma countSpan_base_sound {a len : ℕ} (hle : len ≤ 1) :
    (Finset.filter Nat.Prime (Finset.Ico a (a + len))).card ≤
      (if Nat.beq len 0 then 0 else if notDivBySmall a then 1 else 0) := by
  rcases eq_or_lt_of_le (Nat.zero_le len) with rfl | hpos
  · simp
  · have hlen1 : len = 1 := by linarith
    subst hlen1
    have hbeq : Nat.beq 1 0 = false := rfl
    rw [hbeq]
    have hIco : Finset.Ico a (a + 1) = {a} := Nat.Ico_succ_singleton a
    rw [hIco]
    by_cases hp : a.Prime
    · rw [notDivBySmall_of_prime hp]
      exact (Finset.card_filter_le _ _).trans (by simp)
    · have hempty : Finset.filter Nat.Prime ({a} : Finset ℕ) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro x hx
        rw [Finset.mem_singleton.mp hx]
        exact hp
      rw [hempty, Finset.card_empty]
      exact Nat.zero_le _

private lemma countSpan_sound (d : ℕ) :
    ∀ a len : ℕ, len ≤ 2 ^ d →
      (Finset.filter Nat.Prime (Finset.Ico a (a + len))).card ≤ countSpan d a len := by
  induction d with
  | zero =>
    intro a len hle
    exact countSpan_base_sound (by simpa using hle)
  | succ d ih =>
    intro a len hle
    unfold countSpan
    by_cases h1 : Nat.ble len 1 = true
    · rw [h1]; exact countSpan_base_sound (Nat.le_of_ble_eq_true h1)
    · rw [Bool.eq_false_iff.mpr h1]
      dsimp only
      set h := len / 2 with hh_def
      have hh_le : h ≤ len := Nat.div_le_self len 2
      have h1_le : h ≤ 2 ^ d := by
        have hpow : 2 ^ (d + 1) = 2 * 2 ^ d := by ring
        have h2h : 2 * h ≤ len := Nat.mul_div_le len 2
        linarith
      have h2_le : len - h ≤ 2 ^ d := by
        have hpow : 2 ^ (d + 1) = 2 * 2 ^ d := by ring
        have hdiv : 2 * h + len % 2 = len := Nat.div_add_mod len 2
        have hmod : len % 2 < 2 := Nat.mod_lt len (by norm_num)
        have hsub : (len - h) + h = len := Nat.sub_add_cancel hh_le
        linarith
      have hsplit : Finset.Ico a (a + len) =
          Finset.Ico a (a + h) ∪ Finset.Ico (a + h) (a + h + (len - h)) := by
        have hEq : a + len = a + h + (len - h) := by
          have : (len - h) + h = len := Nat.sub_add_cancel hh_le; linarith
        rw [hEq, Finset.Ico_union_Ico_eq_Ico (Nat.le_add_right a h) (Nat.le_add_right _ _)]
      rw [hsplit, Finset.filter_union]
      exact (Finset.card_union_le _ _).trans
        (Nat.add_le_add (ih a h h1_le) (ih (a + h) (len - h) h2_le))

private lemma primeCounting'_step {a b u_prev u_next : ℕ}
    (hprev : π' a ≤ u_prev) (hab : a ≤ b) (hlen : b - a ≤ 2048)
    (hcnt : countSpan 11 a (b - a) = u_next - u_prev) (hup : u_prev ≤ u_next) :
    π' b ≤ u_next := by
  rw [← Nat.primesBelow_card_eq_primeCounting', Nat.primesBelow_eq_filter_Ico_zero] at hprev ⊢
  have hsub : (b - a) + a = b := Nat.sub_add_cancel hab
  have hsplit : Finset.Ico 0 b = Finset.Ico 0 a ∪ Finset.Ico a (a + (b - a)) := by
    have : a + (b - a) = b := by linarith
    rw [this, Finset.Ico_union_Ico_eq_Ico (Nat.zero_le a) hab]
  rw [hsplit, Finset.filter_union]
  have h1 := countSpan_sound 11 a (b - a) (by norm_num at hlen ⊢; exact hlen)
  rw [hcnt] at h1
  have hsub_u : (u_next - u_prev) + u_prev = u_next := Nat.sub_add_cancel hup
  calc _ ≤ _ + _ := Finset.card_union_le _ _
    _ ≤ u_prev + (u_next - u_prev) := Nat.add_le_add hprev h1
    _ = u_next := by linarith

private lemma jump_step {a b u_prev u_next : ℕ}
    (hprev : π' a ≤ u_prev ∧ ∀ n : ℕ, 365 ≤ n → n < a → 5 * π n < n)
    (hab : a ≤ b) (hlen : b + 1 - a ≤ 2048)
    (hcnt : countSpan 11 a (b + 1 - a) = u_next - u_prev)
    (hup : u_prev ≤ u_next) (h5 : 5 * u_next < a) :
    π' (b + 1) ≤ u_next ∧ ∀ n : ℕ, 365 ≤ n → n < b + 1 → 5 * π n < n := by
  have hpi : π' (b + 1) ≤ u_next := primeCounting'_step hprev.1 (by linarith) hlen hcnt hup
  refine ⟨hpi, fun n h365 hlt => ?_⟩
  rcases lt_or_ge n a with hna | hna
  · exact hprev.2 n h365 hna
  · have hle : π n ≤ u_next := by
      have hnb : n ≤ b := by linarith
      exact (Nat.monotone_primeCounting hnb).trans hpi
    linarith

private lemma upper_bounds_0_4572 :
    π 4572 ≤ 619 ∧
    π 330 ≤ 66 ∧ π 335 ≤ 67 ∧ π 340 ≤ 68 ∧ π 345 ≤ 68 ∧
    π 350 ≤ 70 ∧ π 355 ≤ 71 ∧ π 360 ≤ 72 ∧
    ∀ n : ℕ, 365 ≤ n → n ≤ 4572 → 5 * π n < n := by
  have h0 : π' 0 ≤ 0 := by simp [Nat.primeCounting']
  have h330 : π' 331 ≤ 66 := primeCounting'_step h0 (by norm_num) (by norm_num) rfl (by norm_num)
  have h335 : π' 336 ≤ 67 := primeCounting'_step h330 (by norm_num) (by norm_num) rfl (by norm_num)
  have h340 : π' 341 ≤ 68 := primeCounting'_step h335 (by norm_num) (by norm_num) rfl (by norm_num)
  have h345 : π' 346 ≤ 68 := primeCounting'_step h340 (by norm_num) (by norm_num) rfl (by norm_num)
  have h350 : π' 351 ≤ 70 := primeCounting'_step h345 (by norm_num) (by norm_num) rfl (by norm_num)
  have h355 : π' 356 ≤ 71 := primeCounting'_step h350 (by norm_num) (by norm_num) rfl (by norm_num)
  have h360 : π' 361 ≤ 72 := primeCounting'_step h355 (by norm_num) (by norm_num) rfl (by norm_num)
  have h365 : π' 365 ≤ 72 := primeCounting'_step h360 (by norm_num) (by norm_num) rfl (by norm_num)
  have j0 : π' 365 ≤ 72 ∧ ∀ n : ℕ, 365 ≤ n → n < 365 → 5 * π n < n := ⟨h365, fun _ h1 h2 => by linarith⟩
  have j1 := jump_step j0 (b := 366) (u_next := 72) (by norm_num) (by norm_num) rfl (by norm_num) (by norm_num)
  have j2 := jump_step j1 (b := 372) (u_next := 73) (by norm_num) (by norm_num) rfl (by norm_num) (by norm_num)
  have j3 := jump_step j2 (b := 378) (u_next := 74) (by norm_num) (by norm_num) rfl (by norm_num) (by norm_num)
  have j4 := jump_step j3 (b := 382) (u_next := 75) (by norm_num) (by norm_num) rfl (by norm_num) (by norm_num)
  have j5 := jump_step j4 (b := 388) (u_next := 76) (by norm_num) (by norm_num) rfl (by norm_num) (by norm_num)
  have j6 := jump_step j5 (b := 396) (u_next := 77) (by norm_num) (by norm_num) rfl (by norm_num) (by norm_num)
  have j7 := jump_step j6 (b := 408) (u_next := 79) (by norm_num) (by norm_num) rfl (by norm_num) (by norm_num)
  have j8 := jump_step j7 (b := 420) (u_next := 81) (by norm_num) (by norm_num) rfl (by norm_num) (by norm_num)
  have j9 := jump_step j8 (b := 438) (u_next := 84) (by norm_num) (by norm_num) rfl (by norm_num) (by norm_num)
  have j10 := jump_step j9 (b := 456) (u_next := 87) (by norm_num) (by norm_num) rfl (by norm_num) (by norm_num)
  have j11 := jump_step j10 (b := 478) (u_next := 91) (by norm_num) (by norm_num) rfl (by norm_num) (by norm_num)
  have j12 := jump_step j11 (b := 502) (u_next := 95) (by norm_num) (by norm_num) rfl (by norm_num) (by norm_num)
  have j13 := jump_step j12 (b := 546) (u_next := 100) (by norm_num) (by norm_num) rfl (by norm_num) (by norm_num)
  have j14 := jump_step j13 (b := 600) (u_next := 109) (by norm_num) (by norm_num) rfl (by norm_num) (by norm_num)
  have j15 := jump_step j14 (b := 660) (u_next := 120) (by norm_num) (by norm_num) rfl (by norm_num) (by norm_num)
  have j16 := jump_step j15 (b := 750) (u_next := 132) (by norm_num) (by norm_num) rfl (by norm_num) (by norm_num)
  have j17 := jump_step j16 (b := 876) (u_next := 150) (by norm_num) (by norm_num) rfl (by norm_num) (by norm_num)
  have j18 := jump_step j17 (b := 1048) (u_next := 175) (by norm_num) (by norm_num) rfl (by norm_num) (by norm_num)
  have j19 := jump_step j18 (b := 1290) (u_next := 209) (by norm_num) (by norm_num) rfl (by norm_num) (by norm_num)
  have j20 := jump_step j19 (b := 1636) (u_next := 258) (by norm_num) (by norm_num) rfl (by norm_num) (by norm_num)
  have j21 := jump_step j20 (b := 2202) (u_next := 327) (by norm_num) (by norm_num) rfl (by norm_num) (by norm_num)
  have j22 := jump_step j21 (b := 3082) (u_next := 440) (by norm_num) (by norm_num) rfl (by norm_num) (by norm_num)
  have j23 := jump_step j22 (b := 4548) (u_next := 616) (by norm_num) (by norm_num) rfl (by norm_num) (by norm_num)
  have j24 := jump_step j23 (b := 4572) (u_next := 619) (by norm_num) (by norm_num) rfl (by norm_num) (by norm_num)
  exact ⟨j24.1, h330, h335, h340, h345, h350, h355, h360,
    fun n h365' h4572 => j24.2 n h365' (by linarith)⟩

private lemma filter_coprime_Ico_mul_le (W k q : ℕ) :
    (Finset.filter (fun x => W.Coprime x) (Finset.Ico k (k + q * W))).card ≤
      q * Nat.totient W := by
  induction q with
  | zero => simp
  | succ q ih =>
    have hsplit : Finset.Ico k (k + (q + 1) * W) =
        Finset.Ico k (k + q * W) ∪ Finset.Ico (k + q * W) (k + q * W + W) := by
      have : k + (q + 1) * W = k + q * W + W := by ring
      rw [this, Finset.Ico_union_Ico_eq_Ico (Nat.le_add_right _ _) (Nat.le_add_right _ _)]
    rw [hsplit, Finset.filter_union]
    calc _ ≤ _ + _ := Finset.card_union_le _ _
      _ ≤ q * Nat.totient W + Nat.totient W := by
          rw [Nat.filter_coprime_Ico_eq_totient W (k + q * W)]
          exact Nat.add_le_add_right ih _
      _ = (q + 1) * Nat.totient W := by ring

private lemma primeCounting_add_mul_le {W k q : ℕ}
    (hcop : ∀ p : ℕ, k < p → p.Prime → W.Coprime p) :
    π (k + q * W) ≤ π k + q * Nat.totient W := by
  rw [Nat.primeCounting_eq_primeCounting'_succ, Nat.primeCounting_eq_primeCounting'_succ,
    ← Nat.primesBelow_card_eq_primeCounting', ← Nat.primesBelow_card_eq_primeCounting',
    Nat.primesBelow_eq_filter_Ico_zero, Nat.primesBelow_eq_filter_Ico_zero]
  have hsplit : Finset.Ico 0 (k + q * W + 1) =
      Finset.Ico 0 (k + 1) ∪ Finset.Ico (k + 1) (k + 1 + q * W) := by
    have : k + q * W + 1 = k + 1 + q * W := by ring
    rw [this, Finset.Ico_union_Ico_eq_Ico (Nat.zero_le _) (Nat.le_add_right _ _)]
  rw [hsplit, Finset.filter_union]
  have hsub : Finset.filter Nat.Prime (Finset.Ico (k + 1) (k + 1 + q * W)) ⊆
      Finset.filter (fun x => W.Coprime x) (Finset.Ico (k + 1) (k + 1 + q * W)) := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hIco, hP⟩
    exact Finset.mem_filter.mpr ⟨hIco, hcop p (Finset.mem_Ico.mp hIco).1 hP⟩
  calc _ ≤ _ + _ := Finset.card_union_le _ _
    _ ≤ _ + (Finset.filter (fun x => W.Coprime x) (Finset.Ico (k + 1) (k + 1 + q * W))).card :=
        Nat.add_le_add_left (Finset.card_le_card hsub) _
    _ ≤ _ + q * Nat.totient W :=
        Nat.add_le_add_left (filter_coprime_Ico_mul_le W (k + 1) q) _

private lemma primeCounting_add_le_add (k r : ℕ) : π (k + r) ≤ π k + r := by
  rw [Nat.primeCounting_eq_primeCounting'_succ, Nat.primeCounting_eq_primeCounting'_succ,
    ← Nat.primesBelow_card_eq_primeCounting', ← Nat.primesBelow_card_eq_primeCounting',
    Nat.primesBelow_eq_filter_Ico_zero, Nat.primesBelow_eq_filter_Ico_zero]
  have hsplit : Finset.Ico 0 (k + r + 1) =
      Finset.Ico 0 (k + 1) ∪ Finset.Ico (k + 1) (k + 1 + r) := by
    have : k + r + 1 = k + 1 + r := by ring
    rw [this, Finset.Ico_union_Ico_eq_Ico (Nat.zero_le _) (Nat.le_add_right _ _)]
  rw [hsplit, Finset.filter_union]
  calc _ ≤ _ + _ := Finset.card_union_le _ _
    _ ≤ _ + (Finset.Ico (k + 1) (k + 1 + r)).card :=
        Nat.add_le_add_left (Finset.card_filter_le _ _) _
    _ = _ + r := by rw [Nat.card_Ico, Nat.add_sub_cancel_left]

private lemma totient_primorials :
    Nat.totient 6 = 2 ∧ Nat.totient 30 = 8 ∧ Nat.totient 210 = 48 ∧
    Nat.totient 2310 = 480 ∧ Nat.totient 30030 = 5760 := by
  have hp5 : Nat.Prime 5 := isPrime_of_check rfl
  have hp7 : Nat.Prime 7 := isPrime_of_check rfl
  have hp11 : Nat.Prime 11 := isPrime_of_check rfl
  have hp13 : Nat.Prime 13 := isPrime_of_check rfl
  have ht6 : Nat.totient 6 = 2 := by
    change Nat.totient (2 * 3) = 2
    rw [Nat.totient_mul (rfl : Nat.Coprime 2 3), Nat.totient_prime Nat.prime_two,
      Nat.totient_prime Nat.prime_three]
  have ht30 : Nat.totient 30 = 8 := by
    change Nat.totient (6 * 5) = 8
    rw [Nat.totient_mul (rfl : Nat.Coprime 6 5), ht6, Nat.totient_prime hp5]
  have ht210 : Nat.totient 210 = 48 := by
    change Nat.totient (30 * 7) = 48
    rw [Nat.totient_mul (rfl : Nat.Coprime 30 7), ht30, Nat.totient_prime hp7]
  have ht2310 : Nat.totient 2310 = 480 := by
    change Nat.totient (210 * 11) = 480
    rw [Nat.totient_mul (rfl : Nat.Coprime 210 11), ht210, Nat.totient_prime hp11]
  have ht30030 : Nat.totient 30030 = 5760 := by
    change Nat.totient (2310 * 13) = 5760
    rw [Nat.totient_mul (rfl : Nat.Coprime 2310 13), ht2310, Nat.totient_prime hp13]
  exact ⟨ht6, ht30, ht210, ht2310, ht30030⟩

private lemma coprime_small_of_gt_13 {p : ℕ} (hp : p.Prime) (h13 : 13 < p) :
    Nat.Coprime 6 p ∧ Nat.Coprime 30 p ∧ Nat.Coprime 210 p ∧
    Nat.Coprime 2310 p ∧ Nat.Coprime 30030 p := by
  have hq : ∀ q : ℕ, 0 < q → q ≤ 13 → Nat.Coprime q p := fun q hq0 hq13 =>
    (Nat.coprime_of_lt_prime (ne_of_gt hq0) (lt_of_le_of_lt hq13 h13) hp).symm
  have c6 : Nat.Coprime 6 p := (hq 2 (by norm_num) (by norm_num)).mul_left (hq 3 (by norm_num) (by norm_num))
  have c30 : Nat.Coprime 30 p := c6.mul_left (hq 5 (by norm_num) (by norm_num))
  have c210 : Nat.Coprime 210 p := c30.mul_left (hq 7 (by norm_num) (by norm_num))
  have c2310 : Nat.Coprime 2310 p := c210.mul_left (hq 11 (by norm_num) (by norm_num))
  have c30030 : Nat.Coprime 30030 p := c2310.mul_left (hq 13 (by norm_num) (by norm_num))
  exact ⟨c6, c30, c210, c2310, c30030⟩

/-- Five-level primorial telescoping bound (`30030 → 2310 → 210 → 30 → 6`):
for every `k ≥ 13` and `L : ℕ`, `5 * π (k + L) ≤ 5 * π k + L + 1476`. -/
private lemma five_mul_primeCounting_add_le {k : ℕ} (hk : 13 ≤ k) (L : ℕ) :
    5 * π (k + L) ≤ 5 * π k + L + 1476 := by
  rcases totient_primorials with ⟨ht6, ht30, ht210, ht2310, ht30030⟩
  set q1 := L / 30030 with hq1_d; set r1 := L % 30030 with hr1_d
  set q2 := r1 / 2310 with hq2_d; set r2 := r1 % 2310 with hr2_d
  set q3 := r2 / 210 with hq3_d; set r3 := r2 % 210 with hr3_d
  set q4 := r3 / 30 with hq4_d; set r4 := r3 % 30 with hr4_d
  set q5 := r4 / 6 with hq5_d; set r5 := r4 % 6 with hr5_d
  have hL1 : L = q1 * 30030 + r1 := by have := Nat.div_add_mod L 30030; linarith
  have hL2 : r1 = q2 * 2310 + r2 := by have := Nat.div_add_mod r1 2310; linarith
  have hL3 : r2 = q3 * 210 + r3 := by have := Nat.div_add_mod r2 210; linarith
  have hL4 : r3 = q4 * 30 + r4 := by have := Nat.div_add_mod r3 30; linarith
  have hL5 : r4 = q5 * 6 + r5 := by have := Nat.div_add_mod r4 6; linarith
  have hr1 : r1 < 30030 := Nat.mod_lt L (by norm_num)
  have hr2 : r2 < 2310 := Nat.mod_lt r1 (by norm_num)
  have hr3 : r3 < 210 := Nat.mod_lt r2 (by norm_num)
  have hr4 : r4 < 30 := Nat.mod_lt r3 (by norm_num)
  have hr5 : r5 < 6 := Nat.mod_lt r4 (by norm_num)
  have hq2 : q2 ≤ 12 := by linarith
  have hq3 : q3 ≤ 10 := by linarith
  have hq4 : q4 ≤ 6 := by linarith
  have hq5 : q5 ≤ 4 := by linarith
  have h1 : π (k + q1 * 30030) ≤ π k + q1 * 5760 := ht30030 ▸
    primeCounting_add_mul_le (fun p hp hP => (coprime_small_of_gt_13 hP (by linarith)).2.2.2.2)
  set k1 := k + q1 * 30030 with hk1_def
  have h2 : π (k1 + q2 * 2310) ≤ π k1 + q2 * 480 := ht2310 ▸
    primeCounting_add_mul_le (fun p hp hP => (coprime_small_of_gt_13 hP (by linarith)).2.2.2.1)
  set k2 := k1 + q2 * 2310 with hk2_def
  have h3 : π (k2 + q3 * 210) ≤ π k2 + q3 * 48 := ht210 ▸
    primeCounting_add_mul_le (fun p hp hP => (coprime_small_of_gt_13 hP (by linarith)).2.2.1)
  set k3 := k2 + q3 * 210 with hk3_def
  have h4 : π (k3 + q4 * 30) ≤ π k3 + q4 * 8 := ht30 ▸
    primeCounting_add_mul_le (fun p hp hP => (coprime_small_of_gt_13 hP (by linarith)).2.1)
  set k4 := k3 + q4 * 30 with hk4_def
  have h5 : π (k4 + q5 * 6) ≤ π k4 + q5 * 2 := ht6 ▸
    primeCounting_add_mul_le (fun p hp hP => (coprime_small_of_gt_13 hP (by linarith)).1)
  set k5 := k4 + q5 * 6 with hk5_def
  have h6 : π (k5 + r5) ≤ π k5 + r5 := primeCounting_add_le_add k5 r5
  have hsum : k + L = k5 + r5 := by linarith
  rw [hsum]; linarith

private lemma five_mul_primeCounting_lt {n : ℕ} (hn : 365 ≤ n) : 5 * π n < n := by
  rcases upper_bounds_0_4572 with ⟨h4572, _, _, _, _, _, _, _, hfin⟩
  rcases le_or_gt n 4572 with hle | hgt
  · exact hfin n hn hle
  · set L := n - 4572 with hL_def
    have hn_eq : n = 4572 + L := by have := Nat.sub_add_cancel (le_of_lt hgt); linarith
    rw [hn_eq]
    have htel := five_mul_primeCounting_add_le (k := 4572) (by norm_num) L
    linarith

private lemma primeCounting_five_mul_lt {x : ℕ} (hx : 73 ≤ x) : π (5 * x) < x := by
  have h := five_mul_primeCounting_lt (n := 5 * x) (by linarith)
  linarith

private lemma nat_cases_66_72 {x : ℕ} (h1 : 66 ≤ x) (h2 : x ≤ 72) :
    x = 66 ∨ x = 67 ∨ x = 68 ∨ x = 69 ∨ x = 70 ∨ x = 71 ∨ x = 72 := by
  rcases eq_or_lt_of_le h1 with h | _; · exact Or.inl h.symm
  rcases eq_or_lt_of_le (show 67 ≤ x by linarith) with h | _; · exact Or.inr (Or.inl h.symm)
  rcases eq_or_lt_of_le (show 68 ≤ x by linarith) with h | _; · exact Or.inr (Or.inr (Or.inl h.symm))
  rcases eq_or_lt_of_le (show 69 ≤ x by linarith) with h | _; · exact Or.inr (Or.inr (Or.inr (Or.inl h.symm)))
  rcases eq_or_lt_of_le (show 70 ≤ x by linarith) with h | _; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h.symm))))
  rcases eq_or_lt_of_le (show 71 ≤ x by linarith) with h | _; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h.symm)))))
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by linarith))))))

private lemma primeCounting_five_mul_le_on_band {x : ℕ} (h1 : 66 ≤ x) (h2 : x ≤ 72) :
    π (5 * x) ≤ x := by
  rcases upper_bounds_0_4572 with ⟨_, h330, h335, h340, h345, h350, h355, h360, _⟩
  rcases nat_cases_66_72 h1 h2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h330
  · exact h335
  · exact h340
  · exact h345.trans (by norm_num)
  · exact h350
  · exact h355
  · exact h360

end CertifiedUpperBoundsAndPrimorialWheel

section DynamicalConvergence

private def winMax (f : ℕ → ℕ) (k : ℕ) : ℕ :=
  max (f k) (max (f (k + 1)) (max (f (k + 2)) (max (f (k + 3)) (f (k + 4)))))

private def winMin (f : ℕ → ℕ) (k : ℕ) : ℕ :=
  min (f k) (min (f (k + 1)) (min (f (k + 2)) (min (f (k + 3)) (f (k + 4)))))

private def winSum (f : ℕ → ℕ) (k : ℕ) : ℕ :=
  f (k + 4) + f (k + 3) + f (k + 2) + f (k + 1) + f k

private lemma aGeneral_step (v : Fin 5 → ℕ) (k : ℕ) :
    aGeneral v (k + 5) = π (winSum (aGeneral v) k) := rfl

private lemma winMax_le_iff {f : ℕ → ℕ} {k B : ℕ} :
    winMax f k ≤ B ↔
      f k ≤ B ∧ f (k + 1) ≤ B ∧ f (k + 2) ≤ B ∧ f (k + 3) ≤ B ∧ f (k + 4) ≤ B := by
  simp only [winMax, max_le_iff]

private lemma le_winMin_iff {f : ℕ → ℕ} {k B : ℕ} :
    B ≤ winMin f k ↔
      B ≤ f k ∧ B ≤ f (k + 1) ∧ B ≤ f (k + 2) ∧ B ≤ f (k + 3) ∧ B ≤ f (k + 4) := by
  simp only [winMin, le_min_iff]

private lemma winSum_le_five_mul_winMax (f : ℕ → ℕ) (k : ℕ) :
    winSum f k ≤ 5 * winMax f k := by
  rcases winMax_le_iff.mp (le_rfl : winMax f k ≤ winMax f k) with ⟨h0, h1, h2, h3, h4⟩
  unfold winSum; linarith

private lemma five_mul_winMin_le_winSum (f : ℕ → ℕ) (k : ℕ) :
    5 * winMin f k ≤ winSum f k := by
  rcases le_winMin_iff.mp (le_rfl : winMin f k ≤ winMin f k) with ⟨h0, h1, h2, h3, h4⟩
  unfold winSum; linarith

private lemma exists_eq_winMax (f : ℕ → ℕ) (k : ℕ) :
    ∃ j : ℕ, j < 5 ∧ f (k + j) = winMax f k := by
  unfold winMax
  rcases max_choice (f k) (max (f (k + 1)) (max (f (k + 2)) (max (f (k + 3)) (f (k + 4))))) with h | h
  · exact ⟨0, by norm_num, h.symm⟩
  · rw [h]
    rcases max_choice (f (k + 1)) (max (f (k + 2)) (max (f (k + 3)) (f (k + 4)))) with h1 | h1
    · exact ⟨1, by norm_num, h1.symm⟩
    · rw [h1]
      rcases max_choice (f (k + 2)) (max (f (k + 3)) (f (k + 4))) with h2 | h2
      · exact ⟨2, by norm_num, h2.symm⟩
      · rw [h2]
        rcases max_choice (f (k + 3)) (f (k + 4)) with h3 | h3
        · exact ⟨3, by norm_num, h3.symm⟩
        · exact ⟨4, by norm_num, h3.symm⟩

private lemma aGeneral_pos (v : Fin 5 → ℕ) (hv : ∀ i, 0 < v i) :
    ∀ n : ℕ, 0 < aGeneral v n := fun n => by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => exact hv 0
    | 1 => exact hv 1
    | 2 => exact hv 2
    | 3 => exact hv 3
    | 4 => exact hv 4
    | i + 5 =>
      rw [aGeneral_step]
      have hsum : 5 ≤ winSum (aGeneral v) i := by
        have := ih i (by linarith); have := ih (i + 1) (by linarith)
        have := ih (i + 2) (by linarith); have := ih (i + 3) (by linarith)
        have := ih (i + 4) (by linarith); unfold winSum; linarith
      exact lt_of_lt_of_le (by norm_num)
        (three_le_primeCounting_five.trans (Nat.monotone_primeCounting hsum))

private lemma eventually_le_72 (v : Fin 5 → ℕ) :
    ∃ k₁ : ℕ, ∀ n : ℕ, k₁ ≤ n → aGeneral v n ≤ 72 := by
  have hlt_step : ∀ {k B : ℕ}, 73 ≤ B → winMax (aGeneral v) k ≤ B →
      aGeneral v (k + 5) < B ∧ winMax (aGeneral v) (k + 1) ≤ B := fun {k B} hB hle => by
    have hf : aGeneral v (k + 5) < B := by
      rw [aGeneral_step]
      exact (Nat.monotone_primeCounting ((winSum_le_five_mul_winMax (aGeneral v) k).trans
        (Nat.mul_le_mul_left 5 hle))).trans_lt (primeCounting_five_mul_lt hB)
    rcases winMax_le_iff.mp hle with ⟨_, a1, a2, a3, a4⟩
    exact ⟨hf, winMax_le_iff.mpr ⟨a1, a2, a3, a4, le_of_lt hf⟩⟩
  have hex : ∀ m k : ℕ, winMax (aGeneral v) k = m → ∃ k₁ : ℕ, winMax (aGeneral v) k₁ ≤ 72 := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro k hm
      rcases le_or_gt m 72 with hle | hgt
      · exact ⟨k, hm ▸ hle⟩
      · rcases hlt_step hgt (le_of_eq hm) with ⟨hf5, h1⟩
        rcases hlt_step hgt h1 with ⟨hf6, h2⟩
        rcases hlt_step hgt h2 with ⟨hf7, h3⟩
        rcases hlt_step hgt h3 with ⟨hf8, h4⟩
        rcases hlt_step hgt h4 with ⟨hf9, _⟩
        have hlt5 : winMax (aGeneral v) (k + 5) < m := by
          simp only [winMax, max_lt_iff]; exact ⟨hf5, hf6, hf7, hf8, hf9⟩
        exact ih _ hlt5 (k + 5) rfl
  rcases hex (winMax (aGeneral v) 0) 0 rfl with ⟨k₁, hk₁⟩
  have hstay : ∀ t : ℕ, winMax (aGeneral v) (k₁ + t) ≤ 72 := fun t => by
    induction t with
    | zero => exact hk₁
    | succ t iht =>
      have hf5 : aGeneral v (k₁ + t + 5) ≤ 72 := by
        rw [aGeneral_step]
        exact (Nat.monotone_primeCounting ((winSum_le_five_mul_winMax (aGeneral v) (k₁ + t)).trans
          (Nat.mul_le_mul_left 5 iht))).trans upper_bounds_0_4572.2.2.2.2.2.2.2.1
      rcases winMax_le_iff.mp iht with ⟨_, a1, a2, a3, a4⟩
      exact winMax_le_iff.mpr ⟨a1, a2, a3, a4, hf5⟩
  exact ⟨k₁, fun n hn => by rw [← Nat.add_sub_of_le hn]; exact (winMax_le_iff.mp (hstay (n - k₁))).1⟩

private lemma eventually_ge_66 (v : Fin 5 → ℕ) (hv : ∀ i, 0 < v i) :
    ∃ k₂ : ℕ, ∀ n : ℕ, k₂ ≤ n → 66 ≤ aGeneral v n := by
  have hpos := aGeneral_pos v hv
  have hgt_step : ∀ {k b : ℕ}, 1 ≤ b → b ≤ 65 → b ≤ winMin (aGeneral v) k →
      b < aGeneral v (k + 5) ∧ b ≤ winMin (aGeneral v) (k + 1) := fun {k b} hb1 hb65 hge => by
    have hf : b < aGeneral v (k + 5) := by
      rw [aGeneral_step]
      exact (lt_primeCounting_five_mul hb1 hb65).trans_le (Nat.monotone_primeCounting
        ((Nat.mul_le_mul_left 5 hge).trans (five_mul_winMin_le_winSum (aGeneral v) k)))
    rcases le_winMin_iff.mp hge with ⟨_, a1, a2, a3, a4⟩
    exact ⟨hf, le_winMin_iff.mpr ⟨a1, a2, a3, a4, le_of_lt hf⟩⟩
  have hex : ∀ d k : ℕ, 66 - winMin (aGeneral v) k = d → ∃ k₂ : ℕ, 66 ≤ winMin (aGeneral v) k₂ := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro k hd
      set b := winMin (aGeneral v) k with hb_def
      rcases le_or_gt 66 b with hge66 | hlt66
      · exact ⟨k, hge66⟩
      · have hb1 : 1 ≤ b := le_winMin_iff.mpr
          ⟨hpos k, hpos (k + 1), hpos (k + 2), hpos (k + 3), hpos (k + 4)⟩
        have hb65 : b ≤ 65 := by linarith
        rcases hgt_step hb1 hb65 le_rfl with ⟨hf5, h1⟩
        rcases hgt_step hb1 hb65 h1 with ⟨hf6, h2⟩
        rcases hgt_step hb1 hb65 h2 with ⟨hf7, h3⟩
        rcases hgt_step hb1 hb65 h3 with ⟨hf8, h4⟩
        rcases hgt_step hb1 hb65 h4 with ⟨hf9, _⟩
        have hgt5 : b < winMin (aGeneral v) (k + 5) := by
          simp only [winMin, lt_min_iff]; exact ⟨hf5, hf6, hf7, hf8, hf9⟩
        have hd' : 66 - winMin (aGeneral v) (k + 5) < d := by
          have hsub : 66 - b + b = 66 := Nat.sub_add_cancel (le_of_lt hlt66)
          rcases le_or_gt 66 (winMin (aGeneral v) (k + 5)) with h66 | h66
          · rw [Nat.sub_eq_zero_of_le h66]; linarith
          · have hsub' : 66 - winMin (aGeneral v) (k + 5) + winMin (aGeneral v) (k + 5) = 66 :=
              Nat.sub_add_cancel (le_of_lt h66)
            linarith
        exact ih _ hd' (k + 5) rfl
  rcases hex (66 - winMin (aGeneral v) 0) 0 rfl with ⟨k₂, hk₂⟩
  have hstay : ∀ t : ℕ, 66 ≤ winMin (aGeneral v) (k₂ + t) := fun t => by
    induction t with
    | zero => exact hk₂
    | succ t iht =>
      have hf5 : 66 ≤ aGeneral v (k₂ + t + 5) := by
        rw [aGeneral_step]
        exact le_primeCounting_330.trans (Nat.monotone_primeCounting
          ((Nat.mul_le_mul_left 5 iht).trans (five_mul_winMin_le_winSum (aGeneral v) (k₂ + t))))
      rcases le_winMin_iff.mp iht with ⟨_, a1, a2, a3, a4⟩
      exact le_winMin_iff.mpr ⟨a1, a2, a3, a4, hf5⟩
  exact ⟨k₂, fun n hn => by rw [← Nat.add_sub_of_le hn]; exact (le_winMin_iff.mp (hstay (n - k₂))).1⟩

/-- Unified monotonicity-locking lemma: if `aGeneral v m ≤ M` for all `m ≥ k₃` and
`aGeneral v n₀ = M` for some `n₀ ≥ k₃ + 5`, then `aGeneral v n = M` for all `n ≥ n₀`. -/
private lemma eventually_const_of_hit_upper (v : Fin 5 → ℕ) {k₃ n₀ M : ℕ}
    (hle : ∀ m : ℕ, k₃ ≤ m → aGeneral v m ≤ M)
    (hn₀ : k₃ + 5 ≤ n₀) (hhit : aGeneral v n₀ = M) :
    ∀ t : ℕ, winSum (aGeneral v) (n₀ - 5) ≤ winSum (aGeneral v) (n₀ - 5 + t) ∧
      aGeneral v (n₀ + t) = M := by
  have hsub : n₀ - 5 + 5 = n₀ := Nat.sub_add_cancel (by linarith)
  intro t
  induction t with
  | zero => exact ⟨le_rfl, hhit⟩
  | succ t ih =>
    rcases ih with ⟨hsum_ge, hval⟩
    have hdrop : aGeneral v (n₀ - 5 + t) ≤ M := hle (n₀ - 5 + t) (by linarith)
    have hsum_step : winSum (aGeneral v) (n₀ - 5 + t) ≤ winSum (aGeneral v) (n₀ - 5 + (t + 1)) := by
      unfold winSum
      have hidx : n₀ - 5 + (t + 1) + 4 = n₀ + t := by linarith
      have hidx1 : n₀ - 5 + (t + 1) + 3 = n₀ - 5 + t + 4 := by linarith
      have hidx2 : n₀ - 5 + (t + 1) + 2 = n₀ - 5 + t + 3 := by linarith
      have hidx3 : n₀ - 5 + (t + 1) + 1 = n₀ - 5 + t + 2 := by linarith
      have hidx4 : n₀ - 5 + (t + 1) = n₀ - 5 + t + 1 := by linarith
      rw [hidx, hidx1, hidx2, hidx3, hidx4, hval]
      linarith
    have hsum_ge' : winSum (aGeneral v) (n₀ - 5) ≤ winSum (aGeneral v) (n₀ - 5 + (t + 1)) :=
      hsum_ge.trans hsum_step
    have hgeM : M ≤ aGeneral v (n₀ + (t + 1)) := by
      have hEq2 : n₀ + (t + 1) = (n₀ - 5 + (t + 1)) + 5 := by linarith
      calc M = aGeneral v n₀ := hhit.symm
        _ = aGeneral v ((n₀ - 5) + 5) := by rw [hsub]
        _ = π (winSum (aGeneral v) (n₀ - 5)) := aGeneral_step v (n₀ - 5)
        _ ≤ π (winSum (aGeneral v) (n₀ - 5 + (t + 1))) := Nat.monotone_primeCounting hsum_ge'
        _ = aGeneral v ((n₀ - 5 + (t + 1)) + 5) := (aGeneral_step v (n₀ - 5 + (t + 1))).symm
        _ = aGeneral v (n₀ + (t + 1)) := by rw [← hEq2]
    have hleM : aGeneral v (n₀ + (t + 1)) ≤ M := hle (n₀ + (t + 1)) (by linarith)
    exact ⟨hsum_ge', le_antisymm hleM hgeM⟩

end DynamicalConvergence

/--
For every strictly positive initial 5-tuple `v : Fin 5 → ℕ`, the Pentanacci `π` sequence
`aGeneral v` eventually becomes constant with value in `{66, 67, 68, 70, 71, 72}`.
-/
theorem conjecture :
    ∀ v : Fin 5 → ℕ, (∀ i, 0 < v i) → ∃ c ∈ ({66, 67, 68, 70, 71, 72} : Finset ℕ),
    ∀ᶠ n in Filter.atTop, aGeneral v n = c := by
  intro v hv
  rcases eventually_le_72 v with ⟨k₁, hk₁⟩
  rcases eventually_ge_66 v hv with ⟨k₂, hk₂⟩
  set k₀ := max k₁ k₂ with hk₀_def
  have hband : ∀ n : ℕ, k₀ ≤ n → 66 ≤ aGeneral v n ∧ aGeneral v n ≤ 72 := fun n hn =>
    ⟨hk₂ n ((le_max_right k₁ k₂).trans hn), hk₁ n ((le_max_left k₁ k₂).trans hn)⟩
  have hanti : ∀ k : ℕ, k₀ ≤ k → winMax (aGeneral v) (k + 1) ≤ winMax (aGeneral v) k := by
    intro k hk
    have hM66 : 66 ≤ winMax (aGeneral v) k := (hband k hk).1.trans (le_max_left _ _)
    have hM72 : winMax (aGeneral v) k ≤ 72 := winMax_le_iff.mpr
      ⟨(hband k hk).2, (hband (k + 1) (by linarith)).2, (hband (k + 2) (by linarith)).2,
       (hband (k + 3) (by linarith)).2, (hband (k + 4) (by linarith)).2⟩
    have hf5 : aGeneral v (k + 5) ≤ winMax (aGeneral v) k := by
      rw [aGeneral_step]
      exact (Nat.monotone_primeCounting (winSum_le_five_mul_winMax (aGeneral v) k)).trans
        (primeCounting_five_mul_le_on_band hM66 hM72)
    rcases winMax_le_iff.mp (le_rfl : winMax (aGeneral v) k ≤ winMax (aGeneral v) k) with ⟨_, a1, a2, a3, a4⟩
    exact winMax_le_iff.mpr ⟨a1, a2, a3, a4, hf5⟩
  have hanti_add : ∀ k t : ℕ, k₀ ≤ k → winMax (aGeneral v) (k + t) ≤ winMax (aGeneral v) k := by
    intro k t hk
    induction t with
    | zero => exact le_rfl
    | succ t ih => exact (hanti (k + t) (by linarith)).trans ih
  let S : Set ℕ := { m : ℕ | ∃ t : ℕ, winMax (aGeneral v) (k₀ + t) = m }
  have hSne : S.Nonempty := ⟨winMax (aGeneral v) k₀, 0, rfl⟩
  set M := sInf S with hM_def
  rcases Nat.sInf_mem hSne with ⟨t₀, ht₀⟩
  set k₃ := k₀ + t₀ with hk₃_def
  have hM_eq : ∀ k : ℕ, k₃ ≤ k → winMax (aGeneral v) k = M := by
    intro k hk
    have hEq : k₃ + (k - k₃) = k := Nat.add_sub_of_le hk
    have hleM : winMax (aGeneral v) k ≤ M := by
      rw [← hEq, hM_def, ← ht₀]
      exact hanti_add k₃ (k - k₃) (Nat.le_add_right k₀ t₀)
    have hgeM : M ≤ winMax (aGeneral v) k := by
      refine Nat.sInf_le ⟨t₀ + (k - k₃), ?_⟩
      have : k₀ + (t₀ + (k - k₃)) = k := by linarith
      rw [this]
    exact le_antisymm hleM hgeM
  have hle_all : ∀ m : ℕ, k₃ ≤ m → aGeneral v m ≤ M := fun m hm => by
    rw [← hM_eq m hm]
    exact (winMax_le_iff.mp le_rfl).1
  rcases exists_eq_winMax (aGeneral v) (k₃ + 5) with ⟨j, _, hj⟩
  set n₀ := k₃ + 5 + j with hn₀_def
  have hhit : aGeneral v n₀ = M := hj.trans (hM_eq (k₃ + 5) (by linarith))
  have hconst : ∀ n : ℕ, n₀ ≤ n → aGeneral v n = M := by
    intro n hn
    rw [← Nat.add_sub_of_le hn]
    exact (eventually_const_of_hit_upper v hle_all (by linarith) hhit (n - n₀)).2
  have hM_66 : 66 ≤ M := hhit ▸ (hband n₀ (by linarith)).1
  have hM_72 : M ≤ 72 := hhit ▸ (hband n₀ (by linarith)).2
  have hM_ne_69 : M ≠ 69 := by
    intro h69
    have hstep : aGeneral v (n₀ + 5) = π (5 * M) := by
      rw [aGeneral_step]
      unfold winSum
      rw [hconst n₀ (by linarith), hconst (n₀ + 1) (by linarith),
        hconst (n₀ + 2) (by linarith), hconst (n₀ + 3) (by linarith),
        hconst (n₀ + 4) (by linarith)]
      ring_nf
    have heqM : M = π (5 * M) := (hconst (n₀ + 5) (by linarith)).symm.trans hstep
    rw [h69] at heqM
    have h345 : π 345 ≤ 68 := upper_bounds_0_4572.2.2.2.2.1
    linarith
  have hM_mem : M ∈ ({66, 67, 68, 70, 71, 72} : Finset ℕ) := by
    rcases nat_cases_66_72 hM_66 hM_72 with h | h | h | h | h | h | h
    · rw [h]; simp
    · rw [h]; simp
    · rw [h]; simp
    · exact (hM_ne_69 h).elim
    · rw [h]; simp
    · rw [h]; simp
    · rw [h]; simp
  exact ⟨M, hM_mem, Filter.eventually_atTop.mpr ⟨n₀, hconst⟩⟩

end OeisA100478
