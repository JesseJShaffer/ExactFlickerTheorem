module

public import Goldbach.Research.PowerBitmapClock.TwoHandSpeciesClock
public import LimitsAndBounds.GPFownershipRules
public import Topologies.Domains.ExactExponentDomains_PrimeEx

set_option autoImplicit false
namespace ExactFlickerTheorem.Research.PegBoard
@[expose] public section
open Topologies.Domains.ExactExponentDomains_PrimeEx LimitsAndBounds.GPFownershipRules
open PowerBitmapAndBackfillClock

/-- The vertical hand counts the list with repetitions, including at zero. -/
theorem clock_list (n : ℕ) :
    bigOmega n = n.primeFactorsList.length ∧ (0 < n → 2 ^ bigOmega n ≤ n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => simp [bigOmega, primeDivisorSupport]
    | 1 => simp [bigOmega, primeDivisorSupport]
    | a+2 =>
      let p := (a+2).minFac
      let u := (a+2) / p
      have hp : p.Prime := Nat.minFac_prime (by simp)
      have hu : 1 ≤ u := Nat.div_pos (Nat.minFac_le (by simp)) hp.pos
      have h := ih u (Nat.div_lt_self (by simp) hp.one_lt)
      have he : p*u = a+2 := Nat.mul_div_cancel' (Nat.minFac_dvd _)
      have hb := (clock_hyperbola hp.pos hu).1
      rw [he, bigOmega_prime_eq_one hp, add_comm 1] at hb
      constructor
      · rw [hb, h.1, Nat.primeFactorsList, List.length_cons]
      · intro _
        rw [hb, pow_succ, mul_comm]
        exact (Nat.mul_le_mul hp.two_le (h.2 hu)).trans_eq he

def NatBarrier (n : ℕ) := ∀ m < n, m + bigOmega m ≤ n

theorem prefix_clock_bound {m : ℕ} (hm : m ≤ 99824) : m + bigOmega m ≤ 99840 := by
  rcases Nat.eq_zero_or_pos m with rfl | h
  · simp [bigOmega, primeDivisorSupport]
  have hpow : 2 ^ bigOmega m < 2 ^ 17 := lt_of_le_of_lt ((clock_list m).2 h) (by linarith)
  have he := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp hpow
  linarith

theorem lastFive0 (m : ℕ) (hm : 99825 ≤ m) (hu : m ≤ 99829) : m + bigOmega m ≤ 99840 := by
  interval_cases m
  · have h : bigOmega 99825 = 6 := by rw [show 99825 = 3*(5*(5*(11*(11*(11))))) by norm_num]; (repeat' rw [bigOmega_mul_prime_gpf (by norm_num) (by norm_num)]); rw [bigOmega_prime_eq_one (by norm_num)]
    rw [h]; norm_num
  · have h : bigOmega 99826 = 4 := by rw [show 99826 = 2*(19*(37*(71))) by norm_num]; (repeat' rw [bigOmega_mul_prime_gpf (by norm_num) (by norm_num)]); rw [bigOmega_prime_eq_one (by norm_num)]
    rw [h]; norm_num
  · have h : bigOmega 99827 = 3 := by rw [show 99827 = 7*(13*(1097)) by norm_num]; (repeat' rw [bigOmega_mul_prime_gpf (by norm_num) (by norm_num)]); rw [bigOmega_prime_eq_one (by norm_num)]
    rw [h]; norm_num
  · have h : bigOmega 99828 = 6 := by rw [show 99828 = 2*(2*(3*(3*(47*(59))))) by norm_num]; (repeat' rw [bigOmega_mul_prime_gpf (by norm_num) (by norm_num)]); rw [bigOmega_prime_eq_one (by norm_num)]
    rw [h]; norm_num
  · have h : bigOmega 99829 = 1 := by exact bigOmega_prime_eq_one (by norm_num)
    rw [h]; norm_num

theorem lastFive1 (m : ℕ) (hm : 99830 ≤ m) (hu : m ≤ 99834) : m + bigOmega m ≤ 99840 := by
  interval_cases m
  · have h : bigOmega 99830 = 4 := by rw [show 99830 = 2*(5*(67*(149))) by norm_num]; (repeat' rw [bigOmega_mul_prime_gpf (by norm_num) (by norm_num)]); rw [bigOmega_prime_eq_one (by norm_num)]
    rw [h]; norm_num
  · have h : bigOmega 99831 = 3 := by rw [show 99831 = 3*(107*(311)) by norm_num]; (repeat' rw [bigOmega_mul_prime_gpf (by norm_num) (by norm_num)]); rw [bigOmega_prime_eq_one (by norm_num)]
    rw [h]; norm_num
  · have h : bigOmega 99832 = 4 := by rw [show 99832 = 2*(2*(2*(12479))) by norm_num]; (repeat' rw [bigOmega_mul_prime_gpf (by norm_num) (by norm_num)]); rw [bigOmega_prime_eq_one (by norm_num)]
    rw [h]; norm_num
  · have h : bigOmega 99833 = 1 := by exact bigOmega_prime_eq_one (by norm_num)
    rw [h]; norm_num
  · have h : bigOmega 99834 = 4 := by rw [show 99834 = 2*(3*(7*(2377))) by norm_num]; (repeat' rw [bigOmega_mul_prime_gpf (by norm_num) (by norm_num)]); rw [bigOmega_prime_eq_one (by norm_num)]
    rw [h]; norm_num

theorem lastFive2 (m : ℕ) (hm : 99835 ≤ m) (hu : m ≤ 99839) : m + bigOmega m ≤ 99840 := by
  interval_cases m
  · have h : bigOmega 99835 = 3 := by rw [show 99835 = 5*(41*(487)) by norm_num]; (repeat' rw [bigOmega_mul_prime_gpf (by norm_num) (by norm_num)]); rw [bigOmega_prime_eq_one (by norm_num)]
    rw [h]; norm_num
  · have h : bigOmega 99836 = 4 := by rw [show 99836 = 2*(2*(11*(2269))) by norm_num]; (repeat' rw [bigOmega_mul_prime_gpf (by norm_num) (by norm_num)]); rw [bigOmega_prime_eq_one (by norm_num)]
    rw [h]
  · have h : bigOmega 99837 = 3 := by rw [show 99837 = 3*(3*(11093)) by norm_num]; (repeat' rw [bigOmega_mul_prime_gpf (by norm_num) (by norm_num)]); rw [bigOmega_prime_eq_one (by norm_num)]
    rw [h]
  · have h : bigOmega 99838 = 2 := by rw [show 99838 = 2*(49919) by norm_num]; (repeat' rw [bigOmega_mul_prime_gpf (by norm_num) (by norm_num)]); rw [bigOmega_prime_eq_one (by norm_num)]
    rw [h]
  · have h : bigOmega 99839 = 1 := by exact bigOmega_prime_eq_one (by norm_num)
    rw [h]

theorem barrier_99840 : NatBarrier 99840 := by
  intro m hm
  by_cases a : m ≤ 99824
  · exact prefix_clock_bound a
  by_cases b : m ≤ 99829
  · exact lastFive0 m (by linarith) b
  by_cases c : m ≤ 99834
  · exact lastFive1 m (by linarith) c
  exact lastFive2 m (by linarith) (by linarith)

/-- A closed upper end makes it possible to tile the whole remaining interval. -/
def Covered (b : ℕ) := ∀ n, 99840 < n → n ≤ b → ∃ m < n, n < m + bigOmega m

theorem advance {a b m k : ℕ} (h : Covered a) (h₁ : m ≤ a) (h₂ : b < m+k)
    (hk : bigOmega m = k) : Covered b := by
  intro n hn hu
  rcases le_or_gt n a with he | he
  · exact h n hn he
  · exact ⟨m, h₁.trans_lt he, hk.symm ▸ hu.trans_lt h₂⟩

theorem initial : Covered 99840 := fun _ h hu => (h.not_ge hu).elim

theorem cover99861 : Covered 99861 := by
  have e99840 : bigOmega 99840 = 12 := by rw [show 99840 = 2*(2*(2*(2*(2*(2*(2*(2*(2*(3*(5*(13))))))))))) by norm_num]; (repeat' rw [bigOmega_mul_prime_gpf (by norm_num) (by norm_num)]); rw [bigOmega_prime_eq_one (by norm_num)]
  have h99851 : Covered 99851 := advance initial (by norm_num) (by norm_num) e99840
  have e99850 : bigOmega 99850 = 4 := by rw [show 99850 = 2*(5*(5*(1997))) by norm_num]; (repeat' rw [bigOmega_mul_prime_gpf (by norm_num) (by norm_num)]); rw [bigOmega_prime_eq_one (by norm_num)]
  have h99853 : Covered 99853 := advance h99851 (by norm_num) (by norm_num) e99850
  have e99852 : bigOmega 99852 = 5 := by rw [show 99852 = 2*(2*(3*(53*(157)))) by norm_num]; (repeat' rw [bigOmega_mul_prime_gpf (by norm_num) (by norm_num)]); rw [bigOmega_prime_eq_one (by norm_num)]
  have h99856 : Covered 99856 := advance h99853 (by norm_num) (by norm_num) e99852
  have e99856 : bigOmega 99856 = 6 := by rw [show 99856 = 2*(2*(2*(2*(79*(79))))) by norm_num]; (repeat' rw [bigOmega_mul_prime_gpf (by norm_num) (by norm_num)]); rw [bigOmega_prime_eq_one (by norm_num)]
  have h99861 : Covered 99861 := advance h99856 (by norm_num) (by norm_num) e99856
  exact h99861

theorem cover99873 : Covered 99873 := by
  have e99860 : bigOmega 99860 = 4 := by rw [show 99860 = 2*(2*(5*(4993))) by norm_num]; (repeat' rw [bigOmega_mul_prime_gpf (by norm_num) (by norm_num)]); rw [bigOmega_prime_eq_one (by norm_num)]
  have h99863 : Covered 99863 := advance cover99861 (by norm_num) (by norm_num) e99860
  have e99862 : bigOmega 99862 = 4 := by rw [show 99862 = 2*(7*(7*(1019))) by norm_num]; (repeat' rw [bigOmega_mul_prime_gpf (by norm_num) (by norm_num)]); rw [bigOmega_prime_eq_one (by norm_num)]
  have h99865 : Covered 99865 := advance h99863 (by norm_num) (by norm_num) e99862
  have e99864 : bigOmega 99864 = 7 := by rw [show 99864 = 2*(2*(2*(3*(3*(19*(73)))))) by norm_num]; (repeat' rw [bigOmega_mul_prime_gpf (by norm_num) (by norm_num)]); rw [bigOmega_prime_eq_one (by norm_num)]
  have h99870 : Covered 99870 := advance h99865 (by norm_num) (by norm_num) e99864
  have e99870 : bigOmega 99870 = 4 := by rw [show 99870 = 2*(3*(5*(3329))) by norm_num]; (repeat' rw [bigOmega_mul_prime_gpf (by norm_num) (by norm_num)]); rw [bigOmega_prime_eq_one (by norm_num)]
  have h99873 : Covered 99873 := advance h99870 (by norm_num) (by norm_num) e99870
  exact h99873

theorem cover99887 : Covered 99887 := by
  have e99873 : bigOmega 99873 = 7 := by rw [show 99873 = 3*(3*(3*(3*(3*(3*(137)))))) by norm_num]; (repeat' rw [bigOmega_mul_prime_gpf (by norm_num) (by norm_num)]); rw [bigOmega_prime_eq_one (by norm_num)]
  have h99879 : Covered 99879 := advance cover99873 (by norm_num) (by norm_num) e99873
  have e99879 : bigOmega 99879 = 4 := by rw [show 99879 = 3*(13*(13*(197))) by norm_num]; (repeat' rw [bigOmega_mul_prime_gpf (by norm_num) (by norm_num)]); rw [bigOmega_prime_eq_one (by norm_num)]
  have h99882 : Covered 99882 := advance h99879 (by norm_num) (by norm_num) e99879
  have e99882 : bigOmega 99882 = 5 := by rw [show 99882 = 2*(3*(3*(31*(179)))) by norm_num]; (repeat' rw [bigOmega_mul_prime_gpf (by norm_num) (by norm_num)]); rw [bigOmega_prime_eq_one (by norm_num)]
  have h99886 : Covered 99886 := advance h99882 (by norm_num) (by norm_num) e99882
  have e99886 : bigOmega 99886 = 2 := by rw [show 99886 = 2*(49943) by norm_num]; (repeat' rw [bigOmega_mul_prime_gpf (by norm_num) (by norm_num)]); rw [bigOmega_prime_eq_one (by norm_num)]
  have h99887 : Covered 99887 := advance h99886 (by norm_num) (by norm_num) e99886
  exact h99887

theorem cover99899 : Covered 99899 := by
  have e99887 : bigOmega 99887 = 2 := by rw [show 99887 = 59*(1693) by norm_num]; (repeat' rw [bigOmega_mul_prime_gpf (by norm_num) (by norm_num)]); rw [bigOmega_prime_eq_one (by norm_num)]
  have h99888 : Covered 99888 := advance cover99887 (by norm_num) (by norm_num) e99887
  have e99888 : bigOmega 99888 = 6 := by rw [show 99888 = 2*(2*(2*(2*(3*(2081))))) by norm_num]; (repeat' rw [bigOmega_mul_prime_gpf (by norm_num) (by norm_num)]); rw [bigOmega_prime_eq_one (by norm_num)]
  have h99893 : Covered 99893 := advance h99888 (by norm_num) (by norm_num) e99888
  have e99892 : bigOmega 99892 = 5 := by rw [show 99892 = 2*(2*(13*(17*(113)))) by norm_num]; (repeat' rw [bigOmega_mul_prime_gpf (by norm_num) (by norm_num)]); rw [bigOmega_prime_eq_one (by norm_num)]
  have h99896 : Covered 99896 := advance h99893 (by norm_num) (by norm_num) e99892
  have e99896 : bigOmega 99896 = 4 := by rw [show 99896 = 2*(2*(2*(12487))) by norm_num]; (repeat' rw [bigOmega_mul_prime_gpf (by norm_num) (by norm_num)]); rw [bigOmega_prime_eq_one (by norm_num)]
  have h99899 : Covered 99899 := advance h99896 (by norm_num) (by norm_num) e99896
  exact h99899

theorem cover99913 : Covered 99913 := by
  have e99899 : bigOmega 99899 = 2 := by rw [show 99899 = 283*(353) by norm_num]; (repeat' rw [bigOmega_mul_prime_gpf (by norm_num) (by norm_num)]); rw [bigOmega_prime_eq_one (by norm_num)]
  have h99900 : Covered 99900 := advance cover99899 (by norm_num) (by norm_num) e99899
  have e99900 : bigOmega 99900 = 8 := by rw [show 99900 = 2*(2*(3*(3*(3*(5*(5*(37))))))) by norm_num]; (repeat' rw [bigOmega_mul_prime_gpf (by norm_num) (by norm_num)]); rw [bigOmega_prime_eq_one (by norm_num)]
  have h99907 : Covered 99907 := advance h99900 (by norm_num) (by norm_num) e99900
  have e99904 : bigOmega 99904 = 8 := by rw [show 99904 = 2*(2*(2*(2*(2*(2*(7*(223))))))) by norm_num]; (repeat' rw [bigOmega_mul_prime_gpf (by norm_num) (by norm_num)]); rw [bigOmega_prime_eq_one (by norm_num)]
  have h99911 : Covered 99911 := advance h99907 (by norm_num) (by norm_num) e99904
  have e99911 : bigOmega 99911 = 3 := by rw [show 99911 = 7*(7*(2039)) by norm_num]; (repeat' rw [bigOmega_mul_prime_gpf (by norm_num) (by norm_num)]); rw [bigOmega_prime_eq_one (by norm_num)]
  have h99913 : Covered 99913 := advance h99911 (by norm_num) (by norm_num) e99911
  exact h99913

theorem cover99925 : Covered 99925 := by
  have e99912 : bigOmega 99912 = 6 := by rw [show 99912 = 2*(2*(2*(3*(23*(181))))) by norm_num]; (repeat' rw [bigOmega_mul_prime_gpf (by norm_num) (by norm_num)]); rw [bigOmega_prime_eq_one (by norm_num)]
  have h99917 : Covered 99917 := advance cover99913 (by norm_num) (by norm_num) e99912
  have e99917 : bigOmega 99917 = 2 := by rw [show 99917 = 41*(2437) by norm_num]; (repeat' rw [bigOmega_mul_prime_gpf (by norm_num) (by norm_num)]); rw [bigOmega_prime_eq_one (by norm_num)]
  have h99918 : Covered 99918 := advance h99917 (by norm_num) (by norm_num) e99917
  have e99918 : bigOmega 99918 = 6 := by rw [show 99918 = 2*(3*(3*(7*(13*(61))))) by norm_num]; (repeat' rw [bigOmega_mul_prime_gpf (by norm_num) (by norm_num)]); rw [bigOmega_prime_eq_one (by norm_num)]
  have h99923 : Covered 99923 := advance h99918 (by norm_num) (by norm_num) e99918
  have e99920 : bigOmega 99920 = 6 := by rw [show 99920 = 2*(2*(2*(2*(5*(1249))))) by norm_num]; (repeat' rw [bigOmega_mul_prime_gpf (by norm_num) (by norm_num)]); rw [bigOmega_prime_eq_one (by norm_num)]
  have h99925 : Covered 99925 := advance h99923 (by norm_num) (by norm_num) e99920
  exact h99925

theorem cover99936 : Covered 99936 := by
  have e99925 : bigOmega 99925 = 4 := by rw [show 99925 = 5*(5*(7*(571))) by norm_num]; (repeat' rw [bigOmega_mul_prime_gpf (by norm_num) (by norm_num)]); rw [bigOmega_prime_eq_one (by norm_num)]
  have h99928 : Covered 99928 := advance cover99925 (by norm_num) (by norm_num) e99925
  have e99928 : bigOmega 99928 = 4 := by rw [show 99928 = 2*(2*(2*(12491))) by norm_num]; (repeat' rw [bigOmega_mul_prime_gpf (by norm_num) (by norm_num)]); rw [bigOmega_prime_eq_one (by norm_num)]
  have h99931 : Covered 99931 := advance h99928 (by norm_num) (by norm_num) e99928
  have e99930 : bigOmega 99930 = 4 := by rw [show 99930 = 2*(3*(5*(3331))) by norm_num]; (repeat' rw [bigOmega_mul_prime_gpf (by norm_num) (by norm_num)]); rw [bigOmega_prime_eq_one (by norm_num)]
  have h99933 : Covered 99933 := advance h99931 (by norm_num) (by norm_num) e99930
  have e99932 : bigOmega 99932 = 5 := by rw [show 99932 = 2*(2*(7*(43*(83)))) by norm_num]; (repeat' rw [bigOmega_mul_prime_gpf (by norm_num) (by norm_num)]); rw [bigOmega_prime_eq_one (by norm_num)]
  have h99936 : Covered 99936 := advance h99933 (by norm_num) (by norm_num) e99932
  exact h99936

theorem cover99951 : Covered 99951 := by
  have e99936 : bigOmega 99936 = 8 := by rw [show 99936 = 2*(2*(2*(2*(2*(3*(3*(347))))))) by norm_num]; (repeat' rw [bigOmega_mul_prime_gpf (by norm_num) (by norm_num)]); rw [bigOmega_prime_eq_one (by norm_num)]
  have h99943 : Covered 99943 := advance cover99936 (by norm_num) (by norm_num) e99936
  have e99943 : bigOmega 99943 = 2 := by rw [show 99943 = 17*(5879) by norm_num]; (repeat' rw [bigOmega_mul_prime_gpf (by norm_num) (by norm_num)]); rw [bigOmega_prime_eq_one (by norm_num)]
  have h99944 : Covered 99944 := advance h99943 (by norm_num) (by norm_num) e99943
  have e99944 : bigOmega 99944 = 6 := by rw [show 99944 = 2*(2*(2*(13*(31*(31))))) by norm_num]; (repeat' rw [bigOmega_mul_prime_gpf (by norm_num) (by norm_num)]); rw [bigOmega_prime_eq_one (by norm_num)]
  have h99949 : Covered 99949 := advance h99944 (by norm_num) (by norm_num) e99944
  have e99948 : bigOmega 99948 = 4 := by rw [show 99948 = 2*(2*(3*(8329))) by norm_num]; (repeat' rw [bigOmega_mul_prime_gpf (by norm_num) (by norm_num)]); rw [bigOmega_prime_eq_one (by norm_num)]
  have h99951 : Covered 99951 := advance h99949 (by norm_num) (by norm_num) e99948
  exact h99951

theorem cover99961 : Covered 99961 := by
  have e99950 : bigOmega 99950 = 4 := by rw [show 99950 = 2*(5*(5*(1999))) by norm_num]; (repeat' rw [bigOmega_mul_prime_gpf (by norm_num) (by norm_num)]); rw [bigOmega_prime_eq_one (by norm_num)]
  have h99953 : Covered 99953 := advance cover99951 (by norm_num) (by norm_num) e99950
  have e99952 : bigOmega 99952 = 5 := by rw [show 99952 = 2*(2*(2*(2*(6247)))) by norm_num]; (repeat' rw [bigOmega_mul_prime_gpf (by norm_num) (by norm_num)]); rw [bigOmega_prime_eq_one (by norm_num)]
  have h99956 : Covered 99956 := advance h99953 (by norm_num) (by norm_num) e99952
  have e99954 : bigOmega 99954 = 6 := by rw [show 99954 = 2*(3*(3*(3*(3*(617))))) by norm_num]; (repeat' rw [bigOmega_mul_prime_gpf (by norm_num) (by norm_num)]); rw [bigOmega_prime_eq_one (by norm_num)]
  have h99959 : Covered 99959 := advance h99956 (by norm_num) (by norm_num) e99954
  have e99958 : bigOmega 99958 = 4 := by rw [show 99958 = 2*(23*(41*(53))) by norm_num]; (repeat' rw [bigOmega_mul_prime_gpf (by norm_num) (by norm_num)]); rw [bigOmega_prime_eq_one (by norm_num)]
  have h99961 : Covered 99961 := advance h99959 (by norm_num) (by norm_num) e99958
  exact h99961

theorem cover99979 : Covered 99979 := by
  have e99960 : bigOmega 99960 = 8 := by rw [show 99960 = 2*(2*(2*(3*(5*(7*(7*(17))))))) by norm_num]; (repeat' rw [bigOmega_mul_prime_gpf (by norm_num) (by norm_num)]); rw [bigOmega_prime_eq_one (by norm_num)]
  have h99967 : Covered 99967 := advance cover99961 (by norm_num) (by norm_num) e99960
  have e99967 : bigOmega 99967 = 2 := by rw [show 99967 = 7*(14281) by norm_num]; (repeat' rw [bigOmega_mul_prime_gpf (by norm_num) (by norm_num)]); rw [bigOmega_prime_eq_one (by norm_num)]
  have h99968 : Covered 99968 := advance h99967 (by norm_num) (by norm_num) e99967
  have e99968 : bigOmega 99968 = 9 := by rw [show 99968 = 2*(2*(2*(2*(2*(2*(2*(11*(71)))))))) by norm_num]; (repeat' rw [bigOmega_mul_prime_gpf (by norm_num) (by norm_num)]); rw [bigOmega_prime_eq_one (by norm_num)]
  have h99976 : Covered 99976 := advance h99968 (by norm_num) (by norm_num) e99968
  have e99976 : bigOmega 99976 = 4 := by rw [show 99976 = 2*(2*(2*(12497))) by norm_num]; (repeat' rw [bigOmega_mul_prime_gpf (by norm_num) (by norm_num)]); rw [bigOmega_prime_eq_one (by norm_num)]
  have h99979 : Covered 99979 := advance h99976 (by norm_num) (by norm_num) e99976
  exact h99979

theorem cover99991 : Covered 99991 := by
  have e99979 : bigOmega 99979 = 3 := by rw [show 99979 = 11*(61*(149)) by norm_num]; (repeat' rw [bigOmega_mul_prime_gpf (by norm_num) (by norm_num)]); rw [bigOmega_prime_eq_one (by norm_num)]
  have h99981 : Covered 99981 := advance cover99979 (by norm_num) (by norm_num) e99979
  have e99981 : bigOmega 99981 = 6 := by rw [show 99981 = 3*(3*(3*(7*(23*(23))))) by norm_num]; (repeat' rw [bigOmega_mul_prime_gpf (by norm_num) (by norm_num)]); rw [bigOmega_prime_eq_one (by norm_num)]
  have h99986 : Covered 99986 := advance h99981 (by norm_num) (by norm_num) e99981
  have e99984 : bigOmega 99984 = 6 := by rw [show 99984 = 2*(2*(2*(2*(3*(2083))))) by norm_num]; (repeat' rw [bigOmega_mul_prime_gpf (by norm_num) (by norm_num)]); rw [bigOmega_prime_eq_one (by norm_num)]
  have h99989 : Covered 99989 := advance h99986 (by norm_num) (by norm_num) e99984
  have e99988 : bigOmega 99988 = 4 := by rw [show 99988 = 2*(2*(7*(3571))) by norm_num]; (repeat' rw [bigOmega_mul_prime_gpf (by norm_num) (by norm_num)]); rw [bigOmega_prime_eq_one (by norm_num)]
  have h99991 : Covered 99991 := advance h99989 (by norm_num) (by norm_num) e99988
  exact h99991

theorem cover100000 : Covered 100000 := by
  have e99990 : bigOmega 99990 = 6 := by rw [show 99990 = 2*(3*(3*(5*(11*(101))))) by norm_num]; (repeat' rw [bigOmega_mul_prime_gpf (by norm_num) (by norm_num)]); rw [bigOmega_prime_eq_one (by norm_num)]
  have h99995 : Covered 99995 := advance cover99991 (by norm_num) (by norm_num) e99990
  have e99995 : bigOmega 99995 = 3 := by rw [show 99995 = 5*(7*(2857)) by norm_num]; (repeat' rw [bigOmega_mul_prime_gpf (by norm_num) (by norm_num)]); rw [bigOmega_prime_eq_one (by norm_num)]
  have h99997 : Covered 99997 := advance h99995 (by norm_num) (by norm_num) e99995
  have e99996 : bigOmega 99996 = 5 := by rw [show 99996 = 2*(2*(3*(13*(641)))) by norm_num]; (repeat' rw [bigOmega_mul_prime_gpf (by norm_num) (by norm_num)]); rw [bigOmega_prime_eq_one (by norm_num)]
  have h100000 : Covered 100000 := advance h99997 (by norm_num) (by norm_num) e99996
  exact h100000

theorem overshoot_after_99840 (n : ℕ) (hn : 99840 < n) (hu : n < 10 ^ 5) :
    ∃ m < n, n < m + bigOmega m :=
  cover100000 n hn (by linarith)

theorem erdos_413_bigOmega_largest_barrier_lt_100k_nat :
    IsGreatest {n : ℕ | n < 10 ^ 5 ∧ NatBarrier n} 99840 := by
  refine ⟨⟨by norm_num, barrier_99840⟩, ?_⟩
  intro n hn
  by_contra! h
  obtain ⟨m, hm, ht⟩ := overshoot_after_99840 n h hn.1
  exact ht.not_ge (hn.2 m hm)

end
end ExactFlickerTheorem.Research.PegBoard
