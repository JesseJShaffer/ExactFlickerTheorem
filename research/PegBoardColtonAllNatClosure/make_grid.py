from make_prefix import HERE,proof,begin,finish
from make_prefix import bank
from bisect import bisect_right as idx
ps,_,_=bank(65536)
from schedule import scales
def lk(n):return scales(n)[0]
def lo(k):return k*693147//512
def hi(k):return ((k+1)*693148+511)//512
a=17;d=0; chart=[]
for z,c in ((50,180),(100,560),(256,800),(1024,1050),(8192,1280),(65536,1460)):
 while a<z:
  k=lk(a);l=lo(k);p=idx(ps,a)
  b=min(z,p*l*l//(957000*l+c*1000000000))
  while b>a and idx(ps,b)*hi(lk(b))>1470000*a:b-=1
  assert b>a
  d+=1;chart.append((a,b,k,lk(b),p,idx(ps,b),c))
  a=b
prev="small_start"
out=[begin.replace("RefactorableWitness","PrimeBracketCheck")]
for a,b,k,j,p,q,c in chart:
    out.append(f"theorem piStage{b} : SmallPi {b} {q} := small_advance {prev} {b} {q} {k} {lo(k)} {hi(k)} {j} {lo(j)} {hi(j)} ({proof})")
    prev=f"piStage{b}"
out.append("""
open Chebyshev Real

theorem prime_counting_lower (x : ℝ) (h : 17 ≤ x) :
    0.957*x ≤ ⌊x⌋₊.primeCounting * log x := by
  have hp := log_pos (show 1 < x by linarith)
  apply le_of_mul_le_mul_right _ hp
  by_cases hh : x < (↑(65536:ℕ):ℝ)
  · have z := (piStage65536.2 x h hh).1
    unfold PrimeLower gridScale at z
    nlinarith [Nat.cast_nonneg (α := ℝ) (bonus ⌊x⌋₊)]
  · push_cast at hh
    have z := prime_lower_14 x (le_of_not_gt hh)
    unfold PrimeLower at z
    linarith

theorem prime_counting_upper (n : ℕ) (h : 17 ≤ n) :
    n.primeCounting * log n ≤ 1.47*n := by
  rcases lt_or_ge n 65536 with hn|hn
  · have h' := (piStage65536.2 n (by exact_mod_cast h) (by exact_mod_cast hn)).2
    rwa [Nat.floor_natCast] at h'
  have hl := log65536.1.trans_le (log_le_log (by norm_num) (show (65536:ℝ) ≤ n by exact_mod_cast hn))
  apply le_of_mul_le_mul_right _ (show 0 < log n by linarith)
  nlinarith [prime_upper_14 n hn,Nat.cast_nonneg (α := ℝ) n]

theorem anchor_prime_ratio (n : ℕ) (h : 17 ≤ n) :
    log (FlickerWaveform.EuclideanAnchorBridge.lcmAnchorNat n : ℝ) ≤ 1.47*n := by
  rw [← show ψ (n:ℝ) = log (FlickerWaveform.EuclideanAnchorBridge.lcmAnchorNat n : ℝ) from
    RiemannHypothesis.Research.LcmAnchorChebyshevPsiBridge.chebyshev_psi_eq_log_lcmAnchor n]
  exact (psi_le_primeCounting_mul_log n).trans (prime_counting_upper n h)
""")
(HERE/"PrimeBracketCases.lean").write_text("\n".join(out)+finish)
