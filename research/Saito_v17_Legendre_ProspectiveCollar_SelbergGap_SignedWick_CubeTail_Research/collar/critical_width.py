"""Resolve open/closed fractional collar endpoints using half-integer offset events."""
import argparse
from fractions import Fraction as F
import json
import warnings
import numpy as np
from scipy.optimize import OptimizeWarning,linprog
from receiver import BASE,ROOT,exact_active,exact_check,matrix,rational_vector

def summarize(n,w):
    from receiver import interval
    L=n*n; U=L+2*n
    # A certified zero on a fully included narrower collar bounds the search.
    tmax=L
    for path in (BASE/'witnesses').glob(f'{n}_{w}_*.json'):
        r=json.loads(path.read_bytes())['receipt']
        if r.get('minimum')=='0' and r['universe'] in ('SYM','BUF'):
            lo,hi,_=interval(n,r['universe'],r['parameter'])
            candidate=max(2*(L-lo),2*(hi-L) if hi>U else 0)
            tmax=min(tmax,candidate)
    a,b,rr,keys,_=matrix(n,w,'SYM',2,((2*L-tmax)//2,max(U,(2*L+tmax)//2),0))
    def test(t,exact=False):
        lower=(2*L-t)//2
        upper=max(U,(2*L+t)//2)
        take=(keys<0)|((keys>lower)&(keys<=upper))
        sub=a[:,take]; kk=keys[take]
        c=np.zeros(len(kk)); c[0]=1
        r=linprog(c,A_eq=sub,b_eq=b,bounds=(0,None),method='highs',options={'threads':1})
        assert r.success, (n,w,t,r.message)
        if not exact:return r.fun<1e-7
        for den in (64,4096,1000000):
            x=rational_vector(r.x,den)
            y=rational_vector(r.eqlin.marginals,den)
            if exact_check(sub,b,x,y):break
        else:
            x=exact_active(sub,b,r.x)
            if x is None or not exact_check(sub,b,x,y):
                unit=1<<66
                ticks=[int(F(float(v))*unit//1) for v in r.eqlin.marginals]
                assert sub.indices.min()>=0
                excess=max(0,max(sum(ticks[i] for i in sub.indices[sub.indptr[j]:sub.indptr[j+1]])-(unit if j==0 else 0) for j in range(len(kk))))
                ticks[0]-=excess
                margin=F(sum(t*v for t,v in zip(ticks,map(int,b))),unit)
                if margin<=0:return None
                return dict(twice_radius=t,certified_lower=str(margin),columns=len(kk),
                            y={str(rr[i]):str(F(v,unit)) for i,v in enumerate(ticks) if v})
        return dict(twice_radius=t,minimum=str(x.get(0,F(0))),columns=len(kk),
                    x={str(kk[j]):str(z) for j,z in x.items() if z},
                    y={str(rr[j]):str(z) for j,z in y.items() if z})
    if not test(tmax):
        far=test(tmax,True)
        assert far and F(far.get('minimum',far.get('certified_lower')))>0
        return dict(N=n,W=w,status='positive_through_half',endpoint=far)
    # Stay away from the physical zero-width donor source.
    tmin=2
    if test(tmin):
        early=test(tmin,True)
        assert early and F(early['minimum'])==0
        return dict(N=n,W=w,status='zero_at_radius_one',endpoint=early)
    l,h=tmin,tmax
    while h-l>1:
        m=(l+h)//2
        if test(m):h=m
        else:l=m
    left=test(l,True);right=test(h,True)
    if not left or not right or F(left.get('minimum',left.get('certified_lower')))<=0 or F(right['minimum'])!=0:
        return dict(N=n,W=w,status='unverified')
    return dict(N=n,W=w,status='exact',epsilon=str(F(h//2,L)),zero_at_endpoint=(h%2==0),
                last_positive=left,first_zero=right)

def main():
    warnings.filterwarnings('ignore',category=OptimizeWarning)
    parser=argparse.ArgumentParser()
    parser.add_argument('scales',nargs='*',type=int,default=[128,216,256,512])
    args=parser.parse_args()
    d=ROOT/'collar'/'widths';d.mkdir(exist_ok=True)
    for n in args.scales:
        for w in ((2,6,30) if n<=4096 else (2,6)):
            result=summarize(n,w)
            (d/f'{n}_{w}.json').write_text(json.dumps(result,sort_keys=True,separators=(',',':'))+'\n')
if __name__=='__main__':main()
