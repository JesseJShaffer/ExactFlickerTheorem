"""Physical segment factorization, two native factor carriers and the four-term H1 split."""
from bisect import bisect_right
from fractions import Fraction as F
from hashlib import sha256
from math import gcd, isqrt

S=1<<112
NAMES=('pronic','two_thirds','three_quarters','seven_eighths')
BANK=(1024,4096,16384,65536,262144,1000000)

def root(v,k):
    lo=0;hi=1<<((v.bit_length()+k-1)//k)
    while hi-lo>1:
        m=(lo+hi)//2
        if m**k<=v:lo=m
        else:hi=m
    return hi if hi**k<=v else lo

def prime_bank(n):
    mask=bytearray([1])*(n+1);mask[:2]=bytes(2)
    for q in range(2,isqrt(n)+1):
        if mask[q]:mask[q*q::q]=bytes((n-q*q)//q+1)
    return [q for q,k in enumerate(mask) if k]

def geometry(n,idx):
    w=(min(2*n,4*isqrt(n)+1),root(n**2,3),root(n**3,4),root(n**7,8))[idx]
    return max(n*n+1,n*(n+1)-w//2),w

def gauss(n,a,w):
    out=set()
    for j in range(9):
        b=n-j
        lo=max(1,isqrt(max(0,a-b*b-1))+1);hi=isqrt(max(0,a+w-1-b*b))
        for v in range(lo,hi+1):
            x=b*b+v*v
            if a<=x<a+w and x%2 and gcd(b,v)==1:out.add(x)
    return out

def factor_frame(a,w,ps,limit):
    rem=[a+i for i in range(w)]; rows=[[] for _ in rem]
    for q in ps:
        if q>limit:break
        for j in range((-a)%q,w,q):
            e=0
            while rem[j]%q==0:
                rem[j]//=q;e+=1
            rows[j].append((q,e))
    for row,u in zip(rows,rem):
        if u>1:row.append((u,1))
    return rows

def coords(n,fac):
    r=s=c=1
    for p,e in fac:
        if e==1:r*=p
        elif e%2:c*=p;s*=p**((e-3)//2)
        else:s*=p**(e//2)
    aa=r*c;t=s*c
    assert n==r*s*s*c**3==aa*t*t and gcd(aa,t)==c
    return (r,s,c,aa,t)

def harmonic(ps):
    return (sum(S//p for p in ps),sum((S+p-1)//p for p in ps))

def ticks(x):
    return [x.numerator*S//x.denominator,-((-x.numerator*S)//x.denominator)]

def crest(v):return v-v//2-v//3-v//5+v//30

def oc_bounds(slots,active,head,limit):
    """At each dyadic conductor band count first-owner candidates and cover its prefix with dyadic head blocks.
    A candidate block passes when grouped guarded-ray union in that block is strictly smaller than its cardinal.
    """
    m=len(slots)
    if not m:return {'head':0,'status':'empty','exact_X':0,'floor':0}
    death=[min((p for p,e in active[k] if head<p<=limit and p*p<=k),default=limit+1) for k in slots]
    rank=list(range(m));live=[j for j,u in enumerate(death) if u>limit]
    chart=[-1,*live,m];gaps=[b-a for a,b in zip(chart,chart[1:])]
    x=sum(d*(d-1) for d in gaps);den=m*(m+1);cost=0;stats=[];lo=head
    while lo<limit:
        top=min(limit,max(2*lo,lo+1));prefix=[0]*(m+1)
        for i in rank:prefix[i+1]=prefix[i]+(death[i]<=top)
        first=sum(lo<d<=top for d in death)
        raw=sum(1 for v in slots for p,e in active[v] if lo<p<=top and p*p<=v)
        best=m+1;bestw=0;bestblocks=0
        for b in (1,2,4,8,16,32,64,128):
            spans=[(i,min(i+b,m)) for i in range(0,m,b) if prefix[min(i+b,m)]-prefix[i]<min(i+b,m)-i]
            if spans:
                bound=max(spans[0][1],m-spans[-1][0],max((v[1]-1-u[0] for u,v in zip(spans,spans[1:])),default=0))
                if bound<best:best,bestw,bestblocks=bound,b,len(spans)
        charge=min(m,raw)*2*(best//2)*((best+1)//2)
        cost+=charge;stats.append([lo,top,raw,first,best,bestw,bestblocks,charge]);lo=top
    assert x<=cost
    # Cauchy on k+1 gaps: X+(m+1)>= (m+1)^2/(k+1).
    floor=max(0,((m+1)**2+cost+m)//(cost+m+1)-1)
    assert floor<=len(live) and (cost>=den or floor>=1)
    return dict(head=m,span=m+1,denominator=den,exact_X=x,Cap=cost,ratio=str(F(cost,den)),
                exact_ratio=str(F(x,den)),floor=floor,survivors=len(live),bands=stats)

def physical_burau(all_rough,active,z,n,a,w):
    # Physical sentinels a,a+w make the bankrupt energy exactly w(w-1).
    # The possible slot a is conservatively ignored by this floor.
    chosen=[x for x in all_rough if a<x<a+w]; m=len(chosen)
    bank=[[p for p,e in active[x] if z<p<=n and p*p<=x] for x in chosen]
    admit=[a,*chosen,a+w]
    base=sum((v-u)*(v-u-1) for u,v in zip(admit,admit[1:]))
    total=base;total_raw=base;cuts=[];lo=z
    survived=[a]+[x for x,b in zip(chosen,bank) if not b]+[a+w]
    final=sum((v-u)*(v-u-1) for u,v in zip(survived,survived[1:]))
    while lo<n:
        top=min(n,max(lo+1,2*lo));K=min(m,sum(lo<p<=top for row in bank for p in row))
        # Saturate the first dyadic group in the prefix; upper count every later incidence.
        debit=[int(any(p<=2*z for p in b))+sum(2*z<p<=top for p in b) for b in bank]
        raw=[sum(p<=top for p in b) for b in bank]
        Ds=[]
        for counts in (debit,raw):
            cs=[0]
            for b in counts:cs.append(cs[-1]+b)
            best=w
            for d in (4,8,16,32,64,128):
                good=[(chosen[i],chosen[min(i+d,m)-1]) for i in range(0,m,d)
                      if cs[min(i+d,m)]-cs[i]<min(d,m-i)]
                if good:
                    best=min(best,max(good[0][1]-a,a+w-good[-1][0],
                                      max((v[1]-u[0] for u,v in zip(good,good[1:])),default=0)))
            Ds.append(best)
        price=[K*2*(D//2)*((D+1)//2) for D in Ds]
        total+=price[0];total_raw+=price[1];cuts.append([top,K,*Ds,*price]);lo=top
    assert final<=total<=total_raw
    den=w*(w-1);bound=max(0,(w*w+total+w-1)//(total+w)-1)
    assert bound<=len(survived)-2
    return dict(span=w,denominator=den,head_inner=m,head_energy=base,exact_X=final,
                grouped_Cap=total,ungrouped_Cap=total_raw,exact_ratio=str(F(final,den)),
                grouped_ratio=str(F(total,den)),multi_floor=bound,interior_primes=len(survived)-2,
                stages=cuts)

def frame(n,fi,ps):
    a,w=geometry(n,fi);hi=a+w-1;z=isqrt(n);c=root((n+1)**2-1,3)
    h=root(n**3,8) if fi==0 else w
    assert (c-1)*c*c+1<=a and hi<(c+1)**3 and hi<(z+1)**4
    gaussian=gauss(n,a,w);fac=factor_frame(a,w,ps,n)
    data={};out={}
    slot_hash=sha256();uhead=0
    cutsz=bisect_right(ps,z);V=F(1)
    for p in ps[:cutsz]:V*=F(p-1,p)
    for j,f in enumerate(fac):
        x=a+j;lpf=f[0][0]
        model=coords(x,f)
        # A literal 12|A section, bisected by location before the summaries, and #010 coordinates.
        t,r=divmod(x,60);prefix=int(r<30)
        q=f[0][0];u,rem=divmod(x,q)
        assert x==60*t+r==q*u+rem and rem==0
        slot_hash.update((','.join(map(str,(x,t,r,u,rem,*model,prefix)))+'\n').encode())
        if x in gaussian:assert all(p%4==1 for p,e in f)
        if lpf>h:uhead+=1
        if x%2:data[x]=f
    for label,physical in [('raw',list(data)),('G_N8',sorted(gaussian))]:
        rough=[];pr=0;sa=sb=credit=0;reg=[0]*4;regprime=[0]*4;nc=[0,0];np=[0,0]
        for x in physical:
            f=data[x];mid=[p for p,e in f if z<p<=c and p*p<=x]
            high=[q for q,e in f if c<q<=n and q*q<=x]
            clear=f[0][0]>z
            if clear:
                rough.append(x);sa+=len(mid);sb+=len(high);credit+=len(mid)*len(high)
            pr+=(len(f)==1 and f[0][1]==1)
            for p in mid:
                for q in high:
                    k=x//(p*q);tier=0 if k==1 else 1 if k<=z else 2 if k<(z+1)**2 else 3
                    reg[tier]+=1;regprime[tier]+=clear
                    if tier==2:
                        remaining=[e-int(v==p)-int(v==q) for v,e in f]
                        assert clear==(sum(remaining)==1)
                    group=int(q>2*c);nc[group]+=1;np[group]+=clear
        assert pr==len(rough)-sa-sb+credit and credit==sum(regprime)
        # Weighted four-term split. Two q-bands priced from their permitted odd-cofactor alphabet.
        mids=[p for p in ps[cutsz:bisect_right(ps,c)] if label=='raw' or p%4==1]
        measure=F(len(physical));mr=harmonic(mids);rl=ru=ml=mu=hitwt=F(0);weights=[]
        for j,(y,Y) in enumerate(((c,min(n,2*c)),(2*c,n))):
            qs=[q for q in ps[bisect_right(ps,y):bisect_right(ps,Y)] if label=='raw' or q%4==1]
            if not mids or not qs:weights.append('0');continue
            klo=(a+mids[-1]*qs[-1]-1)//(mids[-1]*qs[-1]);khi=hi//(mids[0]*qs[0])
            low=max(z+1,klo);top=min((z+1)**2-1,khi)
            count=max(0,(khi+1)//2-klo//2)
            wt=F(bisect_right(ps,top)-bisect_right(ps,low-1),count) if count and low<=top else F(0)
            hr=harmonic(qs);rr0=measure*mr[0]*hr[0]/(S*S);rr1=measure*mr[1]*hr[1]/(S*S)
            rl+=rr0;ru+=rr1;ml+=rr0*wt;mu+=rr1*wt;hitwt+=nc[j]*wt;weights.append(str(wt))
        base=(2*V*rl,2*V*ru)
        terms=[base,(ml-base[1],mu-base[0]),(hitwt-mu,hitwt-ml),(credit-hitwt,credit-hitwt)]
        fs=[(ticks(x)[0],ticks(y)[1]) for x,y in terms]
        assert sum(x for x,y in fs)<=S*credit<=sum(y for x,y in fs)
        head=[x for x in physical if data[x][0][0]>h]
        tail_count=0;X1=X2=0;ftdm=0;ftdmHi=0;e2=0;e2hi=0;exp0=0;exp1=0
        # FTDM on the literal cofactor-head survivor set.  q>max(L,h); at most one hit.
        if label=='raw':
            # Even x cannot clear h>=2 on these fixtures, so the odd carrier is sufficient.
            assert len(head)==uhead
        tailqs=ps[bisect_right(ps,w):bisect_right(ps,n)]
        if label=='G_N8':tailqs=[q for q in tailqs if q%4==1]
        heads=set(head);nh=len(head);phase_checks=0;g5_checks=0
        J=(a-1)//(max(1,n)+1)
        for q in tailqs:
            u=(a-1)//q+1;x=q*u;hit=int(x in heads);tail_count+=hit;v=q*hit-nh
            ftdm+=v*v*S//q;ftdmHi+=(v*v*S+q-1)//q
            e2+=v*v*S//(q*q);e2hi+=(v*v*S+q*q-1)//(q*q)
            exp0+=nh*S//q;exp1+=(nh*S+q-1)//q
            
            jump=crest(hi//q)-crest(min(hi//q,max(J,(a-1)//q)))
            assert abs(jump)<=1
            X1+=jump;X2+=abs(jump)
            for d in (1,2,3,5,7,11):
                hit0=(u%d==0 and x<=hi);src=(a-1)%(d*q)
                assert hit0==(src>=d*q-w);phase_checks+=1
            # G5 for qW PERIOD with physical origin a: quotient list has precisely W successive u.
            W=12;end=(a+q*W-1)//q;assert end-u+1==W and end+1==u+W
            g5_checks+=1
        # Factored Count comparison on rough capacity through min(w,n).
        medium=[x for x in physical if data[x][0][0]>min(w,n)]
        if (w+1)**3>=(n+1)**2 and h==w:assert len(medium)-tail_count==pr
        out[label]=dict(odd_sites=len(physical),z=z,c=c,T=len(rough),A=sa,B=sb,P=credit,primes=pr,
                        regimes=reg,rough_regimes=regprime,weights=weights,four_terms_ticks=fs,
                        plain_fullhead_cubic_predicate=(w+1)**3>=(n+1)**2,medium=len(medium),C=tail_count,
                        tail_sources=len(tailqs),head_slots=nh,charged_floor=len(medium)-tail_count,
                        FTDM_sum_Bq_squared_over_q_ticks=[ftdm,ftdmHi],energy_of_Bq_over_q_ticks=[e2,e2hi],
                        frozen_head_mean_ticks=[exp0,exp1],CS_squared_bound_ticks=e2hi*len(tailqs),
                        shadow_signed=X1,shadow_abs=X2,duality_tests=phase_checks,phase_sections=g5_checks,
                        burau=oc_bounds(rough,data,z,n),physical_burau=physical_burau(rough,data,z,n,a,w))
    return dict(N=n,a=a,L=w,h=h,address_carrier_sha256=slot_hash.hexdigest(),rows=out)
