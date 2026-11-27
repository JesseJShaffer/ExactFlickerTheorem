"""Exact common-stride portfolios on three nested physical carriers."""
from common20 import *
from itertools import combinations
from collections import defaultdict
from screen18 import character,residues
from t2gen import factor
from balls16 import iv,pt,outer,I

def bits(a):
    return int.from_bytes(np.packbits(a,bitorder='little').tobytes(),'little')

def run():
    ref=read(B19/'t2.json'); fields=ref['library']; by=defaultdict(list)
    for d in fields:
        for p,e in factor(d):
            if 2<p<d and e==1:by[p].append(d)
    portfolios=[(p,ds) for p,ff in sorted(by.items()) for size in (2,3) for ds in combinations(ff,size)]
    rows=[]
    for q in (31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101):
        a=np.arange(q*q,q**3-2,2,dtype=np.int64)
        owner=history.odd_owners(int(a[0]),len(a)+1,history.primes(math.isqrt(q**3)))
        l,u=owner[:-1],owner[1:]; win=bits((l==0)&(u==0))
        both=lambda z:bits(((l==0)|(l>=z))&((u==0)|(u>=z)))
        masks=[(1<<len(a))-1,both(17),both(q)]
        lanes=[bits(a%4==j) for j in (1,3)]
        assert np.all((a+2)%4==4-a%4)
        records=[]
        for p,ff in sorted(by.items()):
            if len(ff)<2:continue
            # Store physical n in each residue and each required pair of complementary signs.
            rp=a%p; leg=residues(p);streams={}
            for d in ff:
                co=d//p
                signed_p=p if p%4==1 else -p
                other=-d//signed_p
                c1=character(other,a);c2=character(other,a+2)
                parts={(j,k):[bits((rp==r)&(c1==j)&(c2==k)) for r in range(p)] for j in (-1,1) for k in (-1,1)}
                data=[]
                for shift in range(p):
                    v=0
                    for r in range(p):
                        j=-int(leg[(r+shift)%p]);k=-int(leg[(r+shift+2)%p])
                        if j and k:v|=parts[j,k][r]
                    data.append(v)
                streams[d]=data
            for pp,ds in portfolios:
                if pp!=p:continue
                stride=math.lcm(*(d//p for d in ds))
                assert all(d//math.gcd(stride,d)==p for d in ds)
                union=[]
                for j in range(p):
                    v=0
                    for d in ds:v|=streams[d][stride*j%p]
                    union.append(v)
                scales=[]
                for carrier in masks:
                    N=carrier.bit_count();xs=[(v&carrier).bit_count() for v in union]
                    s=sum(xs);t=sum(v*v for v in xs);V=p*t-s*s
                    loss=(union[0]&carrier&~win).bit_count()
                    floor=max(0,-((math.isqrt((p-1)*V)-s)//p))
                    assert floor<=min(xs) and (floor>loss)==(s>p*loss and (s-p*loss)**2>(p-1)*V)
                    eta=outer(1-iv.ln(pt(F(V,p*p)))/(2*iv.ln(I(N)))) if V else None
                    scales.append(dict(N=N,s=s,t=t,V=V,loss=loss,floor=floor,surplus=floor-loss,
                      ratio=rat((s-p*loss)**2,(p-1)*V),eta_C1=eta,origin=[(union[0]&carrier&b).bit_count() for b in lanes]))
                if len(ds)==2 and q<=71:
                    old=next(v for r in ref['rows'] if r['q']==q for v in r['records'] if v['p']==p and v['pair']==list(ds))
                    assert all(scales[-1][k]==old[k] for k in ('s','t','floor','loss','surplus'))
                records.append(dict(p=p,conductors=ds,stride=stride,carriers=scales))
        rows.append(dict(q=q,records=records));print('twins',q,flush=True)
    return dict(carriers=['odd','through13','full_q_rough'],eta_scale=10**9,rows=rows)
if __name__=='__main__':save('t2.json',run())
