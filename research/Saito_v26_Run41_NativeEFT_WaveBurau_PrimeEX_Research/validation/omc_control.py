"""Independent PA-only OMC6 census on each entire target and its +2 neighbor."""
from math import isqrt
from pathlib import Path
import json
import numpy as np
root=Path(__file__).resolve().parents[1]
def check():
 expected=json.loads((root/'gt/receipt.json').read_text())['goldbach']
 upper=max(map(int,expected))+2
 # Odd address x=2i+1; ordinary square-onset Boolean sieve is independent of
 # the owner's factor/strike-rank producer and serves only as a finite control.
 flags=np.ones((upper+1)//2,dtype=np.bool_);flags[0]=False
 for q in range(3,isqrt(upper)+1,2):
  if flags[q//2]:flags[(q*q)//2::q]=False
 for key,data in expected.items():
  for shift,field in ((0,'omc'),(2,'next_omc')):
   E=int(key)+shift;m=E//2;stop=m//2;v=[0]*6
   # i from one through the largest index with 2i+1<m.
   for i in range(1,stop,524288):
    k=min(stop,i+524288);l=flags[i:k];u=flags[m-k:m-i][::-1]
    assert len(l)==len(u)
    n=k-i;lo=int(np.count_nonzero(l));hi=int(np.count_nonzero(u));w=int(np.count_nonzero(l&u))
    for j,value in enumerate((n,lo,hi,lo-w,n-lo-hi+w,w)):v[j]+=value
   assert v==data[field],(E,v,data[field])
 print('Independent odd Boolean raster: all 48 OMC cardinalities across the eight targets match.')
if __name__=='__main__':check()
