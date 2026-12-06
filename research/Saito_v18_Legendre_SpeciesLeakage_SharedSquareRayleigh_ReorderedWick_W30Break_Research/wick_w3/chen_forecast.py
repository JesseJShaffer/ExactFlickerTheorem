"""Finite quotient-wheel Selberg squares and even degree-two Geode upper cuts."""
from common import *
from forecast import prices,prime_bank
from itertools import combinations
from math import isqrt,gcd,lcm
F=Fraction
@cache
def factors(x):
    f=[];d=2
    while d*d<=x:
        if x%d==0:
            f.append(d);x//=d
            if x%d==0:return None
        d+=1
    if x>1:f.append(x)
    return tuple(f)

def dots(gram):
    # Exact Gauss-Jordan minimization of a positive-semidefinite Gram
    # on lambda[0]=1. Its normal equations are consistent even if singular.
    A=[list(map(F,row[1:]))+[-F(row[0])] for row in gram[1:]]
    m=len(A);rank=0;piv=[]
    for j in range(m):
        pivot=next((r for r in range(rank,m) if A[r][j]),None)
        if pivot is None:continue
        A[rank],A[pivot]=A[pivot],A[rank]
        inv=1/A[rank][j]
        A[rank]=[v*inv for v in A[rank]]
        for r in range(m):
            if r!=rank and A[r][j]:
                coeff=A[r][j];A[r]=[a-coeff*b for a,b in zip(A[r],A[rank])]
        piv.append(j);rank+=1
    assert all(not any(row) for row in A[rank:])
    lam=[F(1)]+[F(0)]*m
    for i,j in enumerate(piv):lam[j+1]=A[i][-1]
    assert all(sum(v*t for v,t in zip(row,lam))==0 for row in gram[1:])
    upper=sum(v*t for v,t in zip(gram[0],lam))
    assert upper>=0
    return upper,lam
@cache
def setup(y):
    output=[]
    for v in range(1,y+1):
        ps=factors(v)
        if ps is None:continue
        terms=[(1,1)]
        for r in ps:terms+=[(t*r,-s)for t,s in terms]
        E=[e for e in range(1,isqrt(y//v)+1) if factors(e) is not None and gcd(e,v)==1]
        table=[[[(lcm(e,f)*t,s)for t,s in terms]for f in E]for e in E]
        output.append((v,E,table))
    return output
def make(n,rows):
    q=2*n;ps=prime_bank(n);caps=[]
    zmin=min(s['z'] for r in rows for s in r['reordered']['shapes'])
    for p in ps:
        if p<=zmin:continue
        y=q//p
        best=list(prices(n,p));which=[['plain'] for _ in best]
        for v,E,T in setup(y):
            mats=[[[sum(s*prices(n,p*d)[k]for d,s in terms)for terms in row] for row in T] for k in range(3)]
            for k,g in enumerate(mats):
                val,lam=dots(g);u=n if k==1 else 1
                upper=int(val//u)*u
                if upper<best[k]:
                    best[k]=upper;which[k]=['Selberg',v,E,[str(x)for x in lam]]
        # Three initial quotient primes with every pair product supported. For
        # r divisible by a selected prime, (3-2r+C(r,2))/3 is nonnegative.
        head=[r for r in [2,3,5,7,11,13,17,19] if r<=y]
        for size in (2,3,4):
            for group in combinations(head,size):
                if group[-1]*group[-2]>y:continue
                pairs=[a*b for a,b in combinations(group,2)]
                for k,unit in enumerate((1,n,1)):
                    val=3*prices(n,p)[k]-2*sum(prices(n,p*r)[k]for r in group)+sum(prices(n,p*r)[k]for r in pairs)
                    cap=val//(3*unit)*unit
                    assert cap>=0
                    if cap<best[k]:best[k]=cap;which[k]=['G2',list(group)]
        caps.append([p,best,which])
    out=[]
    for rr in rows:
        r=rr['reordered'];parts=[]
        for k,s in enumerate(r['shapes']):
            z=s['z'];lo=s['last_positive'];u=sum(cap[k]for p,cap,_ in caps if p>z)
            assert z**3>n*n+2*n and lo>0
            parts.append(dict(shape=NAMES[k],z=z,L=lo,U_P2=u,prime_lower=lo-u,
                tightening_needed=str(F(u,lo)),alpha_min='1/2',alpha_max='1'))
        out.append(dict(N=n,W=r['W'],shapes=parts,target_label_queries=0))
    return out,caps
def main():
    src=json.loads((ROOT/'forecasts/F5.json').read_bytes())
    out=[];proof=[]
    for n in sorted({r['reordered']['N']for r in src['rows']}):
        rows,caps=make(n,[r for r in src['rows'] if r['reordered']['N']==n]);out.extend(rows)
        proof.append(dict(N=n,quotient_slice_certificates=caps))
    e=dict(evidence_class='PROSPECTIVE_SEALED',target_label_queries=0)
    dump(ROOT/'forecasts/F7.json',dict(id='F7',**e,rows=out,support_digest=sha256(json.dumps(proof,separators=(',',':'),sort_keys=True).encode()).hexdigest()))
    dump(ROOT/'receipts/wick_chen_certificates.json',dict(**e,rows=proof))
if __name__=='__main__':main()
