"""Character transport and the two distinct collars on each operator's own scale."""
from shared import *
import gmpy2 as gp
from fractions import Fraction as F
from itertools import combinations
from balls16 import iv,pt,I,outer,ends

def run():
    dips=read(B20/'t3_dipoles.json');grids=[]
    for rec in dips:
        d,h=rec['D'],rec['h'];P=rec['P']
        assert sum(p*ch*k for p,ch,k in rec['owners'] if p>2)==rec['compressed']
        assert 1+rec['even']+rec['head']+rec['compressed']==-d*h
        if d==85507:assert P==37 and gp.kronecker(-d,P)==0
        for W in (1,30,210):
            A=math.lcm(d,W)
            slots=range(A) if A<=10000 else sorted({v for v in (0,1,2,3,5,7,29,d//2,d-1,d,A//2,A-1,P,P*P) if v<A})
            cnt=0;ticks=hashlib.sha256()
            # The boundary n=A belongs to tail 1 at residue zero.
            for t in (0,1,2,3):
                for r in slots:
                    n=t*A+r
                    if n==0:continue
                    ch=int(gp.kronecker(-d,n))
                    assert ch==gp.kronecker(-d,r)
                    for p in {2,P,29}:
                        g=grid(n,A,p)
                        assert g[:2]==[t,r] and g[3]==(t*(A%p)+r)%p
                    ticks.update(f'{n},{ch};'.encode());cnt+=1
            grids.append(dict(D=d,W=W,A=A,T=3,copies=cnt,sha=ticks.hexdigest(),
                weighted_wave=-(A//d)*d*h))
    laws=read(B20/'laws.json');old=read(B20/'t3_adaptive.json')
    by={(r['D'],r['medium'],r['label']):r for r in old['rows']}
    cuts=laws['high_depth_boundaries'];tests=[]
    labels={'ordinary':1,'W30':30,'W210':210,'PX':0}
    sig=pt(F(3,4))
    for label,W in labels.items():
        if W:
            ps=[p for p in (2,3,5,7) if W%p==0]
            terms=[(math.prod(s),(-1)**len(s)) for n in range(len(ps)+1) for s in combinations(ps,n)]
            assert terms==[tuple(t) for t in laws['collar'][str(W)]['terms']]
            pole=math.prod((F(p*p-1,p*p) for p in ps),start=F(1))
            C=iv.sqrt(iv.pi)/(2*pt(pole))
            f=sum((m*I(b)**(-2*sig) for b,m in terms),I(0));g=pt(pole)
        else:
            # Bound zeta(3/2) by direct sums plus the two integral-test tails.
            k=1000;partial=sum(I(i)**(-2*sig) for i in range(1,k+1))
            lo=ends(partial+2/iv.sqrt(I(k+1)))[0];hi=ends(partial+2/iv.sqrt(I(k)))[1]
            from balls16 import hull
            f=1/hull(lo,hi);g=6/iv.pi**2;C=iv.pi**2*iv.sqrt(iv.pi)/12
        # Exact pole-component collar divided by 2^k * 2h. Non-unit wheels have a nonzero pole term.
        pole_collar=(f-g)/(1-sig)
        for (D,med,lab),r in by.items():
            if lab!=label:continue
            for target,cbox in cuts.items():
                if target=='log':continue
                kl=ends(pt(F(cbox[0]))*iv.ln(I(D)))[0]
                ku=ends(pt(F(cbox[1]))*iv.ln(I(D)))[1]
                k=math.ceil(ku);assert k==math.ceil(kl)
                # Positive Tonelli identity. Tail j>K bounded using the old uniform continuum majorant.
                x=2*iv.pi/iv.sqrt(I(D));K=len(r['critical'])-1
                tail=outer(2*(iv.pi**2/6)*iv.sqrt(iv.pi)*9/(2*iv.sqrt(x)*2**K))[1]
                a=2*sum(v[0] for v in r['critical'][k+1:]);b=tail+2*sum(v[1] for v in r['critical'][k+1:])
                l=max(a,r['J'][k][0]);u=min(b,r['J'][k][1]);assert l<=u
                tests.append(dict(D=D,medium=med,operator=label,threshold=target,k=k,
                    debit=r['critical'][k],tonelli=[l,u],C=outer(C),normalized_pole_collar=outer(pole_collar)))
    return dict(grids=grids,adaptive=tests,threshold_enclosures=cuts,scale=10**9,
        sigma='3/4',P37=next(r['P'] for r in dips if r['D']==85507))
if __name__=='__main__':emit('transport',run())

