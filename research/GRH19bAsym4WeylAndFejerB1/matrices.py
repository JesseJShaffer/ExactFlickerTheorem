"""Rational checks of the exact raw, restricted and dropped-channel grids."""
from fractions import Fraction as Q
from hashlib import sha256
from math import isqrt
import json
from generate import bareiss,KINDS

def ldlt(matrix):
    # Symmetric elimination with rational Schur updates and explicit matrix reconstruction.
    n=len(matrix)
    a=[[Q(v) for v in row] for row in matrix]
    d=[]
    cols=[]
    for j in range(n):
        pivot=a[j][j]
        assert pivot
        c=[Q(0)]*j+[a[i][j]/pivot for i in range(j,n)]
        cols.append(c)
        d.append(pivot)
        for i in range(j+1,n):
            for k in range(j+1,n):
                a[i][k]-=pivot*c[i]*c[k]
    for i in range(n):
        for j in range(n):
            assert sum(p*c[i]*c[j] for p,c in zip(d,cols))==matrix[i][j]
    return d


def basis_gram(raw,pole):
    if not pole:
        return raw
    vectors=[{0:-pole[j],j:pole[0]} for j in range(1,len(raw))]
    assert all(sum(pole[i]*v for i,v in vec.items())==0 for vec in vectors)
    return [[sum(a*b*raw[i][j] for i,a in left.items() for j,b in right.items())
             for right in vectors] for left in vectors]


BILLION=1000000000
TICKS=1000000000000000000000

def pd(a):
    t=1
    while a:
        v=a[0][0]
        if v<=0:
            return False
        a=[[(v*y-x*z)//t for y,z in zip(row[1:],a[0][1:])] for x,row in
           ((r[0],r) for r in a[1:])]
        t=v
    return True

def edge(form,mass,low):
    # Exact sign bisection on Bᵀ(M - λI)B and Bᵀ(λI - M)B.
    lo,hi=0,10000*TICKS
    def inside(t):
        factor=1 if low else -1
        return pd([[factor*(x*TICKS-y*t*BILLION) for x,y in zip(r,s)] for r,s in zip(form,mass)])
    while lo+1<hi:
        mid=(lo+hi)//2
        if inside(mid)==low:
            lo=mid
        else:
            hi=mid
    assert inside(lo)==low and inside(hi)!=low
    return lo,hi

def ratio(x,y):
    return Q(x[0],y[1]),Q(x[1],y[0])

def report(bounds):
    return [[v.numerator,v.denominator] for v in bounds]

def check(data,track):
    stats={}
    for order,ladder in [(1,'compact_fejer_B1_ladder_25'),(3,'compact_cubic_B3_ladder_25')]:
        for kind in KINDS:
            key=f'{kind}_{order}'
            g=data[key]
            m,p=g['raw'],g['pole']
            row=next(r for r in track[ladder] if r['H']==9699690 and r['conductor']==kind)
            assert len(m)==10 and all(len(x)==10 for x in m)
            assert (len(p)==10 and p[0]>0) if kind in ('zeta','dedekind_Q_i','dedekind_Q_sqrt3') else not p
            form=basis_gram(m,p)
            mass=basis_gram([[int(i==j) for j in range(10)] for i in range(10)],p)
            d=ldlt(form)
            assert min(d)>0
            neg=sum(v<0 for v in ldlt(m))
            arch_neg=sum(v<0 for v in ldlt(basis_gram(g['arch'],p)))
            pole_quad=sum(y*z*v for y,r in zip(p,m) for z,v in zip(p,r))
            assert arch_neg and neg==int(bool(p)) and (not p or pole_quad<0)
            panel=[v for r in bareiss(form) for v in r]
            digest=sha256(json.dumps(panel,separators=(',',':')).encode()).hexdigest()
            if order==3:
                ck=track['primorial_19_9699690_certs'][kind]
                assert [z for i,r in enumerate(m) for z in r[:i+1]]==ck['raw_lower_55']
                assert p==ck['pole_10'] and pole_quad==ck['pole_quad_numerator']
                assert digest==ck['bareiss_panel_sha256']
            lo,hi=edge(form,mass,True),edge(form,mass,False)
            assert abs(Q(lo[0],TICKS)-Q(*row['ortho_lambda_min']))<Q(1,1000000000000)
            stats[key]=dict(raw_negative=neg,arch_only_negative=arch_neg,pole_read=pole_quad,
                            positive=len(d),min_ticks=lo,max_ticks=hi,panel_sha256=digest,
                            condition=report(ratio(hi,lo)),compact_tail=0)
    dipoles=[]
    for r,nano in zip(data['dipoles']['rows'],(-1536692618,-365642505),strict=True):
        fine=r[0]+r[1]-r[2]+r[3]
        val=Q(fine,data['dipoles']['grid'])
        assert round(val*BILLION)==nano and val<0
        dipoles.append(dict(total_ticks=fine,nano=nano,component_sum=sum(
            (-1 if i==2 else 1)*round(Q(x*BILLION,data['dipoles']['grid'])) for i,x in enumerate(r))))
    mins={j:min(v['min_ticks'] for k,v in stats.items() if k.endswith(j)) for j in ('1','3')}
    gain=ratio(mins['1'],mins['3'])
    assert 4124<gain[0]<gain[1]<4125
    # log H = 23 log 2 + log(H/2^23). Bound both by the atanh series.
    H=9699690
    def log_bounds(z):
        a=(z-1)/(z+1)
        p=a
        tot=Q(0)
        for k in range(1,82,2):
            tot+=2*p/k
            p*=a*a
        return tot,tot+2*p/(83*(1-a*a))
    L=[23*x+y for x,y in zip(log_bounds(Q(2)),log_bounds(Q(H,1<<23)))]
    s=isqrt(H*TICKS*TICKS)
    z=stats['zeta_3']['min_ticks']
    T=(Q(TICKS*TICKS,(s+1)*z[1])/L[1],Q(TICKS*TICKS,s*z[0])/L[0])
    assert Q(314,10)<T[0]<T[1]<Q(315,10)
    return dict(H=H,matrices=stats,denominator=TICKS,dipoles=dipoles,
        gain_ratio_min_over_five=report(gain),untapered_ratio_zeta_1e12=[int(t*1000000000000) for t in T],
        drop_prime_fail=sum(x['arch_only_negative']>0 for x in stats.values()),
        drop_pole_fail=sum(x['raw_negative']>0 for x in stats.values()))
