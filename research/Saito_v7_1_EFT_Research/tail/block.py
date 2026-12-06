"""Whole block and leave-one-out receivers; all inequalities are integer comparisons."""
from fractions import Fraction as F
from math import isqrt
from common import W,S as NAT_TICKS,BITS,SLOTS,ceil
K=5400

LANES={'whole':(None,None),'lower':(0,None),'upper':(1,None),'chi_plus':(None,0),'chi_minus':(None,1),
       'lower_plus':(0,0),'lower_minus':(0,1),'upper_plus':(1,0),'upper_minus':(1,1)}
def lane(row,half,chi):
    coord=[]
    for tail,shift in ((0,0),(1,0),(1,1)):
        lo=hi=0
        for h in range(2):
            for c in range(2):
                if (half is not None and half!=h) or (chi is not None and chi!=c):continue
                for r in range(6):
                    i=2*(r+6*(tail+2*(c+2*h)));v=W[(r+shift)%6]
                    a,b=row[i:i+2]
                    lo+=v*(a if v>0 else b);hi+=v*(b if v>0 else a)
        coord.extend((lo,hi))
    return tuple(coord)
def rad(x,y):
    q=max(4*(a*a-a*b+b*b) for a in x for b in y)
    r=isqrt(q//3)
    return r+(3*r*r<q)
def small_check(path,table,bit=False):
    S=NAT_TICKS
    # Independent trial factorization confined to this tiny validation case.
    def prime(q):return q>1 and all(q%d for d in range(2,isqrt(q)+1))
    def price(q):
        e=q.bit_length()-1;u=1<<e
        if bit:
            i=(q*SLOTS)//u-SLOTS
            return (e*BITS+table[i],e*BITS+table[i+1]+1)
        i,rem=divmod(q<<10,u);den=i*u
        return [e*table[-1][0]+table[i-1024][0]+(rem*S//den)*2047//2048,
                e*table[-1][1]+table[i-1024][1]+ceil(rem*S,den)]
    n=51;z=isqrt(isqrt(isqrt(n**9)));b=[0]*96;events=0
    for j in range(2,(n*n+2*n)//(z+1)+1):
        for q in range(max(z,n*n//j)+1,(n*n+2*n)//j+1):
            if prime(q):
                i=2*(j%6+6*((j>6)+2*((q%4==3)+2*(j*q>n*(n+1)))))
                a,c=price(q);b[i]+=a;b[i+1]+=c;events+=1
    assert list(map(int,path.read_text().split()))==[n,events,*b]
def assemble(paths,table,bit=False):
    S=BITS if bit else NAT_TICKS
    C=(4153*S if bit else 2879*S)//10**6
    rows=[];events=0
    for path in paths:
        for s in path.read_text().splitlines():
            n,k,*raw=map(int,s.split());assert n==10**6+len(rows) and len(raw)==96
            rows.append([lane(raw,*m) for m in LANES.values()]);events+=k
    assert len(rows)==K
    H=sum(range(10**6,10**6+K))
    merged=[[sum(row[l][q] for row in rows) for q in range(6)] for l in range(len(LANES))]
    full_lo,full_hi=merged[0][2:4];assert full_lo>C*H
    E=F(6573568213,31250000000000);c=F(10054,10000)
    lim=F(7,30)-F(59,20)*2*E*(c*c+1)/(c*c-1);assert lim>F(2879,10**6)
    if bit:
        assert F(C,S)*F(6931474,10**7)<F(2879,10**6)
    else:assert table[-1][1]<=6931474
    scale=1000;log2hi=(S if bit else table[-1][1]);lres={}
    for l,name in enumerate(LANES):
        _,_,XL,XH,YL,YH=merged[l];share=1 if l==0 else 2 if l<=4 else 4
        regimes={}
        for leave in (False,True):
            count=K-leave;best=None;measured=None;rmax=F(0);span=[]
            for i,row in enumerate(rows):
                n=10**6+i;hlo,hhi,xlo,xhi,ylo,yhi=row[l];whole=row[0]
                hf=H-(n if leave else 0)
                # Leave-one-out source certificate independently checked for every deleted row.
                flo=full_lo-(whole[3] if leave else 0);fhi=full_hi-(whole[2] if leave else 0)
                assert flo>C*hf
                xl=XL-(xhi if leave else 0);xh=XH-(xlo if leave else 0)
                yl=YL-(yhi if leave else 0);yh=YH-(ylo if leave else 0)
                # K*t_n - sum t is exactly unchanged on deleting n (same rounding envelope also valid).
                pen=rad((K*xlo-XH,K*xhi-XL),(K*ylo-YH,K*yhi-YL))
                imbalance=share*xl-fhi if share!=1 else 0
                prior=C*hf+imbalance
                value=F((hlo*count-pen)*share+prior,share*count*S*n)
                direct=F(hlo*count+xl-pen,count*S*n)
                if best is None or value<best[0]:
                    best=(value,n,{'head_lower_ticks':hlo,'radius_upper_numerator_ticks':pen,
                        'source_lower_numerator_ticks':prior,'source_numerator_denominator':share,
                        'number_sources':count,'source_index_sum':hf})
                if measured is None or direct<measured[0]:measured=(direct,n)
                rmax=max(rmax,F(pen,count*S*n))
            value,n,components=best
            # Some useful exact rational product statements have non-power-of-ten denominators.
            m=(scale*value*S)//log2hi
            assert value>0 and scale*value*S>=m*log2hi
            regimes['leave_one_out' if leave else 'full_sources']={
                'worst_n':n,'strict_lower_ticks_per_n':int(value*S),'exact_lower_price_per_n':str(value),
                'product_k_m':[scale,m],'worst_decomposition':components,
                'max_radius_over_n_upper':str(rmax),'measured_source_min_lower_ticks_per_n':int(measured[0]*S)}
        lres[name]=regimes
    return {'full_carrier':True,'prefix_cap_used':False,'indices':[10**6,10**6+K-1],'events':events,'K':K,
        'index_sum':H,'price_unit':('integer powers of two' if bit else 'natural-log tick enclosure'),'price_scale':S,'unit_atom_2_ticks_upper':log2hi,'source_mean_liminf_from_v6':str(lim),
        'finite_source_mean_lower':str(F(full_lo,S*H)),'finite_source_mean_upper':str(F(full_hi,S*H)),
        'source_mean_threshold':str(F(C,S)),'lanes':lres}
