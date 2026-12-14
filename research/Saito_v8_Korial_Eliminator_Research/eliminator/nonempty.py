"""Test the 30,030 peel on a nonempty tail, retaining each physical j*a*b."""
from pathlib import Path
from math import isqrt
import json,sys
from run import source_primes,address
HERE=Path(__file__).resolve().parent
def scan(n,W):
    L=n*n;U=L+2*n;z=isqrt(isqrt(isqrt(n**9)));pmax=isqrt(U//(W+1));bmax=U//((W+1)*(W+1))
    root=isqrt(bmax)
    owners=source_primes(pmax);prime_bank_max=pmax;assert isqrt(U//(W+1))<=prime_bank_max
    head=source_primes(root);allhit=bytearray(bmax+1);oldhit=bytearray(bmax+1)
    for p in head:
        for j in range(p*p,bmax+1,p):
            allhit[j]=1
            if p<37:oldhit[j]=1
    counts=[0,0,0];examples=[None,None,None];signed=[[0,0] for _ in range(3)]
    rr=(-2,-1,1,2,1,-1)
    for a in owners:
        if a<=W:continue
        high=U//((W+1)*a)
        for b in range(a,high+1):
            v=a*b
            if v<=z:continue
            first=max(W+1,L//v+1);last=U//v
            for j in range(first,last+1):
                category=2 if oldhit[b] else 1 if allhit[b] else 0
                m=j*v;ad=address(m,6,a,a);assert ad[-2:]==[j*b,0]
                counts[category]+=1;signed[category][0]+=rr[j%6];signed[category][1]+=rr[(j+1)%6]
                if examples[category] is None:examples[category]=[j,a,b,m,ad]
    return dict(n=n,W=W,first_owner_ceiling=pmax,cofactor_ceiling=bmax,square_root_cofactor_ceiling=root,
                mask_sources=len(head),retained=counts[0],shadowed_missed_by_37=counts[1],shadowed_seen_by_37=counts[2],
                signed_xy=signed,witnesses=examples,full_carrier=True,prefix_cap_used=False,prime_bank_max=prime_bank_max)
def main():
    out=[scan(n,30030) for n in (1000000,1002160,6000000)]
    assert out[0]['retained']==out[1]['retained']==0 and out[2]['retained'] and out[2]['shadowed_missed_by_37']
    dest=HERE/'nonempty.json'
    if '--write' in sys.argv:dest.write_text(json.dumps(out,indent=2)+'\n')
    else:assert json.loads(dest.read_text())==out
    print('30,030 peel: two empty physical carriers and an independent nonempty scale replayed.')
if __name__=='__main__':main()
