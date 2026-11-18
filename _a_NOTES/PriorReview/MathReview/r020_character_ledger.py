#!/usr/bin/env python3
"""Small independent complex-character check of R020 exact joint prime/cofactor identity.
This audit is finite; the tensor character formula has a separate universal proof.
"""
import cmath, itertools, json
from pathlib import Path
from math import gcd, isqrt
from bisect import bisect_right

def primes(n):
 return [x for x in range(2,n+1) if all(x%d for d in range(2,isqrt(x)+1))]

def generator(p):
 for g in range(2,p):
  vals=[pow(g,k,p) for k in range(p-1)]
  if len(set(vals))==p-1:return g
 raise ValueError(p)

def data(p):
 g=generator(p);idx={pow(g,j,p):j for j in range(p-1)}
 def char(k,a):
  a%=p
  if a==0:return 0j
  return cmath.exp(2j*cmath.pi*k*idx[a]/(p-1))
 return char


def main():
 local=0;maximum=0.0
 for p in [3,5,7,11,13]:
  c=data(p)
  for E in [0,1,2,3,4,5,7,12,30,100]:
   for k in range(p-1):
    actual=sum((int((E-a)%p!=0)*c(-k,a) for a in range(1,p)),0j)/(p-1)
    predicted=(1.0 if k==0 else 0.0) if E%p==0 else ((p-2)/(p-1) if k==0 else -c(-k,E)/(p-1))
    maximum=max(maximum,abs(actual-predicted));assert abs(actual-predicted)<1e-12
    local+=1
 tests=[]
 for E in [100,122,200,500]:
  ps=[3,5,7];W=105;cs={p:data(p) for p in ps}
  k_choices=list(itertools.product(*[range(p-1) for p in ps]))
  def ctuple(ks,n):
   value=1+0j
   for p,k in zip(ps,ks):value*=cs[p](k,n)
   return value
  def getcoef(ks):
   value=1+0j
   for p,k in zip(ps,ks):
    if E%p==0:fac=(1.0 if k==0 else 0.0)
    else:fac=(p-2)/(p-1) if k==0 else -cs[p](-k,E)/(p-1)
    value*=fac
   return value
  coefs={k:getcoef(k) for k in k_choices}
  alpha=coefs[(0,0,0)].real
  units=[a for a in range(1,W) if gcd(a,W)==1]
  for a in units:
   reconstruction=sum(coefs[k]*ctuple(k,a) for k in k_choices)
   truth=int(gcd(E-a,W)==1)
   maximum=max(maximum,abs(reconstruction-truth));assert abs(reconstruction-truth)<1e-11
  pr=primes(E);M=E//2
  pool=[q for q in pr if 7<q<=M]
  pairs=[(p,q) for p in pr if p>7 and p*p<=E-3 for q in pr if q>=p and M<=p*q<=E-3]
  signed_source=sum(int(gcd(E-q,W)==1) for q in pool)
  signed_upper=sum(int(gcd(E-p*q,W)==1) for p,q in pairs)
  A={k:sum(ctuple(k,q) for q in pool) for k in k_choices}
  B={k:sum(ctuple(k,p)*ctuple(k,q) for p,q in pairs) for k in k_choices}
  character_gap=sum(coefs[k]*(A[k]-B[k]) for k in k_choices)
  assert abs(character_gap-(signed_source-signed_upper))<1e-9
  tests.append(dict(E=E,W=W,alpha=alpha,P=len(pool),T=len(pairs),source_core=signed_source,cofactor_core=signed_upper,character_gap=character_gap.real,main=alpha*(len(pool)-len(pairs)),coupled_error=character_gap.real-alpha*(len(pool)-len(pairs))))
 result=dict(status='PASS',local_fourier_coefficients_tested=local,global_unit_classes_tested=4*48,character_gap_tests=len(tests),max_complex_error=maximum,examples=tests)
 out=Path('/mnt/data/r020_work/R020_Character_Fourier_Audit.json')
 out.write_text(json.dumps(result,indent=2)+'\n')
 print(json.dumps(result,indent=2))
if __name__=='__main__':main()
