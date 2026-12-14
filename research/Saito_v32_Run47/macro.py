"""Correlated non-singleton q-block / T-band lattice relaxation.
A complete physical cover, deliberately NOT the full-head correlated producer.
No individual T-strip or destination factor cell is counted prospectively.
"""
from replay import root,ceildiv,fact,mask,power,prod
from collections import Counter
WINDOWS=[(10000,100009800,100010200,401),(100000,10000099368,10000100632,1265),(104300,10878593656,10878594944,1289),(262144,68719737856,68719739904,2049),(1000000,1000000998000,1000001002000,4001),(100000,10000085000,10000114984,29985)]

def floor_sum(n,m,a,b,ops):
    # Signed Euclidean recursion: sum_{0<=i<n} floor((a*i+b)/m).
    assert n>=0 and m>0
    z=0
    while True:
        A,a=divmod(a,m);B,b=divmod(b,m);z+=A*n*(n-1)//2+B*n
        y=a*n+b;ops['floor_descent']+=1
        if y<m:return z
        n,b=divmod(y,m);m,a=a,m

def band_cap(lo,hi,a,U,M,rails,ops):
    # T=c*q+u, b=1. Tangent below a/q, secant above U/q. Same rail in both terms.
    m=(lo+hi)//2;c=max(1,(a+m*m//2)//(m*m));mh=m*m;lh=lo*hi;z=0
    for rq in rails:
        start=lo+(rq-lo)%M
        if start>hi:continue
        n=(hi-start)//M+1
        for ru in rails:
            T0=(c*rq+ru)%M
            # upper floor for T, and strict-below-lower floor, both along q=q0+M*i.
            A=c*lh-U; B=U*(lo+hi)-T0*lh
            C=c*mh-a; D=2*a*m-T0*mh-1
            cap=floor_sum(n,M*lh,A*M,A*start+B,ops)-floor_sum(n,M*mh,C*M,C*start+D,ops)
            assert cap>=0;z+=cap;ops['rail_pair_bands']+=1
    return z,c

def prospective(ps):
    ops=Counter();checks=0
    for n in range(10):
        for m in range(1,12):
            for a,b in [(-21,19),(11,-20),(0,0),(31,81)]:
                assert floor_sum(n,m,a,b,ops)==sum((a*i+b)//m for i in range(n));checks+=1
    M=120;rails=[r for r in range(M) if r%2 and r%3 and r%5]
    rows=[]
    for N,a,U,cut in WINDOWS:
        # Head support is native clipped proper-strike complement. No destination label queries.
        head=[p for p in ps if p<=cut];R=(1<<(U-a+1))-1
        for p in head:R &= ~mask(a,U,p,0) # raw head filter, physical x>cut
        assert a>cut
        R=R.bit_count();ops=Counter();blocks=[];lo=cut+1;end=root(U)
        qcurv=root(root(N**3))//2
        # Width 240 or greater; merge the last fragment. No individual T levels enumerated.
        while lo<=end:
            width=max(240,lo//100);hi=min(end,lo+width-1)
            if 0<end-hi<240:hi=end
            if hi-lo+1<240:
                raise AssertionError('requested block too narrow')
            cap,c=band_cap(lo,hi,a,U,M,rails,ops)
            region='below' if hi<qcurv else 'above' if lo>=qcurv else 'straddle'
            blocks.append({'lo':lo,'hi':hi,'c':c,'cap':cap,'region':region});lo=hi+1
        raw=sum(b['cap'] for b in blocks);cap=min(R,raw)
        rows.append({'N':N,'window':[a,U],'head_cut':cut,'R':R,'square_invariant_modulus':M,'W':30,'q_curv':qcurv,'raw_cap':raw,'cap':cap,'floor':R-cap,'straddling_subtotal':sum(b['cap'] for b in blocks if b['region']=='straddle'),'below_subtotal':sum(b['cap'] for b in blocks if b['region']=='below'),'above_subtotal':sum(b['cap'] for b in blocks if b['region']=='above'),'blocks':blocks,'ops':dict(ops),'head_mask_steps':len(head),'minimum_block_width':min(b['hi']-b['lo']+1 for b in blocks),'singleton_T_cells_counted':0,'full_head_on_factor_strips':False,'cost_scope':'floor descent and rail bands separately counted; not full primitive-op accounting','scope':'both factor rails mod120; full head only in physical supply; correlated T-band conservative cover, NOT full-head macro gate','target_label_queries':0})
    return {'floor_sum_reference_checks':checks,'rows':rows}

def post(data,ps):
    from bisect import bisect_left
    out=[]
    for d in data['rows']:
        a,U=d['window'];cut=d['head_cut'];head=[p for p in ps if p<=cut];ends=[b['hi'] for b in d['blocks']];actual=[0]*len(ends);PA=0;phase=0;challenger=False
        for x in range(a,U+1):
            if any(x%p==0 for p in head):continue
            f=fact(x,ps);q=min(f)
            if q==x:PA+=1;continue
            u=x//q;i=bisect_left(ends,q);b=d['blocks'][i];l,h,c=b['lo'],b['hi'],b['c'];m=(l+h)//2
            assert l<=q<=h and q%2 and q%3 and q%5 and u%2 and u%3 and u%5
            T=c*q+u;assert (T-c*q)*m*m>=a*(2*m-q) and (T-c*q)*l*h<=U*(l+h-q)
            # b=1,c unit at the chosen source power; retain nonunit case separately.
            for p in (2,3,5,7,11,13):
                for e in (1,2,3):
                    pe=p**e
                    if c%p:
                        beta_q=(-q)%pe;beta_u=(u*pow(c, p**(e-1)*(p-1)-1,pe))%pe
                        assert (c*(beta_u-beta_q)-T)%pe==0;phase+=1
            actual[i]+=1
            if x==10878594697:assert q==3889 and u==2797273;challenger=True
        assert all(n<=b['cap'] for n,b in zip(actual,d['blocks'])) and PA+sum(actual)==d['R'] and PA>=d['floor']
        out.append({'N':d['N'],'head_cut':cut,'PA':PA,'composite_owner_pairs':sum(actual),'block_caps_verified':len(actual),'phase_power_checks':phase,'challenger_covered':challenger,'floor_sound':True})
    return out
