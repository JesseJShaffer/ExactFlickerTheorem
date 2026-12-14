"""Verify fourth-root logarithmic measures, translated phases and affine mixtures."""
from fractions import Fraction as F
from itertools import combinations
from math import gcd,isqrt,prod
from pathlib import Path
import argparse,json
from game import equilibrium
from incidence import (TICK,PREC,PERIOD,CREDITS,FACES,brute,ceil,histogram,ledger,logint)

HERE=Path(__file__).resolve().parent
POINTS=(10_000,48_925,100_000,250_000,1_000_000)
MODES=(6,10,15,30)
HEAD=(2,3,5,7)
Q=10**6

def add(*bounds): return tuple(map(sum,zip(*bounds)))
def scale(f,b): return (f*b[0],f*b[1]) if f>=0 else (f*b[1],f*b[0])
def scaled(b,den):
    lo,hi=(F(i,den) for i in b)
    return [lo.numerator*Q//lo.denominator,ceil(hi.numerator*Q,hi.denominator)]

def sum_mask(seq,mask): return add(*(b for i,b in enumerate(seq) if mask(i)))
def modes(d,j): return prod(1-p*(j%p==0) for p in HEAD if d%p==0)
def translate(hist,ws):
    M=len(ws)
    acc=[sum_mask(hist,lambda i,r=r:i%M==r) for r in range(M)]
    return [add(*(scale(ws[(s+r)%M],b) for r,b in enumerate(acc))) for s in range(M)]

def square(b):
    l,h=b
    return (0 if l<=0<=h else min(l*l,h*h),max(l*l,h*h))

def rms(arr,den):
    a,b=add(*(square(x) for x in arr))
    def floor_root(s):
        q=F(s,len(arr)*den*den)*Q**2
        return isqrt(q.numerator//q.denominator)
    return [floor_root(a),floor_root(b)+1]

def metrics(arr,den):
    return dict(physical=scaled(arr[0],den),
                minimum=scaled((min(x for x,y in arr),min(y for x,y in arr)),den),
                maximum=scaled((max(x for x,y in arr),max(y for x,y in arr)),den),
                rms=rms(arr,den))

def legacy():
    defs=[("canonical30",30,{1:20,6:-20,10:-20,15:-20,30:-20}),
          ("min_jump30",30,{1:20,2:-1,3:-1,6:-17,10:-16,15:-16,30:-32}),
          ("two_group210",210,{1:20,10:-40,21:-120})]
    return {name:([-jump.get(gcd(j,W),0) for j in range(W)],20)
            for name,W,jump in defs}

def mvar(arr):
    middles=[F(x+y,2) for x,y in arr]
    assert sum(middles)==0
    return sum(k*k for k in middles)/len(arr)

def optimal(arrays):
    variances=[mvar(arr) for arr in arrays]
    inv=[1/v for v in variances]
    return [v/sum(inv) for v in inv]

def combination(arrays,weights):
    return [add(*(scale(w,arr[i%len(arr)]) for w,arr in zip(weights,arrays))) for i in range(30)]

def min_rms_bounds(arrays,den):
    # Different exact conductors have disjoint translation Fourier support.
    v=[scale(F(1,len(arr)),add(*(square(x) for x in arr))) for arr in arrays]
    vals=[1/sum(F(1,w[k]) for w in v) for k in (0,1)]
    def floor_root(u):
        q=u*Q**2/(den*den)
        return isqrt(q.numerator//q.denominator)
    return [floor_root(vals[0]),floor_root(vals[1])+1]

def model(W):
    ps=[p for p in HEAD if W%p==0]
    factors=[prod(ss) for k in range(len(ps)+1) for ss in combinations(ps,k)]
    phi=lambda v:prod(p-1 for p in ps if v%p==0)
    out={}
    for g in sorted(factors):
        # Coefficients of T0, Delta, then coefficients of 2N log(p).
        rho=F(phi(W//g),W)
        vals=[rho,rho-int(g==1)]+[rho*(-1 if g%p==0 else F(1,p-1)) for p in ps]
        out[g]=[str(x) for x in vals]
    # Radial table is also an inverse at arbitrary physical input.
    trial=[i**2+5 for i in range(W)]
    sums={d:sum(y*modes(d,r) for r,y in enumerate(trial)) for d in factors}
    for g in factors:
        got=F(phi(W//g),W)*sum(F(modes(d,g)*sums[d],phi(d)) for d in factors)
        assert got==sum(y for r,y in enumerate(trial) if gcd(r,W)==g)
    return dict(W=W,columns=['T0','Delta']+['2N log '+str(p) for p in ps],classes=out)

def analyze(N,cells,window_lengths):
    den=N*TICK
    features=[[tuple(cell[k][1:]) for cell in cells] for k in range(5)]
    prime_hist=features[4]
    centered=[add(h,scale(-1,length)) for h,length in zip(prime_hist,window_lengths)]
    before_q=[add(scale(3,c),scale(-1,b)) for c,b in zip(centered,features[3])]
    four={}
    for g in [1,2,3,6]:
        cnt=[sum(row[i][0] for j,row in enumerate(cells) if gcd(j,6)==g) for i in range(5)]
        logs=[scaled(sum_mask(h,lambda j:gcd(j,6)==g),den) for h in features]
        four[g]=dict(counts=cnt,logs_N=logs)
    face_logs=[]
    jump=[-modes(6,j) for j in range(6)]
    for h in features:
        face_logs.append(scaled(translate(h,jump)[0],den))
    mats=[[translate(h,[-modes(d,j) for j in range(d)]) for d in MODES] for h in (prime_hist,centered)]
    weights=optimal(mats[0])
    wc=optimal(mats[1])
    groups={}
    banks={**{f'B{d}':([-modes(d,j) for j in range(d)],1) for d in MODES},**legacy()}
    for name,(ws,unit) in banks.items():
        raw=translate(prime_hist,ws)
        single=translate(centered,ws)
        pair_only=translate(before_q,ws)
        groups[name]=dict(raw=metrics(raw,den*unit),length_centered=metrics(single,den*unit),
                          length_centered_before_Q=metrics(pair_only,3*den*unit))
        if name in legacy():
            W=len(ws)
            divisors=[d for d in range(1,W+1) if W%d==0]
            drift=(F(0),F(0))
            for d in divisors:
                b=sum((-1)**sum((d//e)%p==0 for p in HEAD)*(-ws[e%W])
                      for e in divisors if d%e==0)
                drift=add(drift,scale(F(-2*b,unit*d*PREC),logint(d)))
            groups[name]['two_drift']=scaled(drift,1)
            groups[name]['drift_adjusted_raw']={k:scaled(add(scale(F(1,den*unit),bound),drift),1)
                for k,bound in [('physical',raw[0]),('minimum',(min(l for l,h in raw),min(h for l,h in raw))),
                                ('maximum',(max(l for l,h in raw),max(h for l,h in raw)))]}
    for label,w in [('minimum_raw_rms',weights),('minimum_centered_rms',wc),('small_rational_mix',[F(7,12),F(1,4),F(1,10),F(1,15)])]:
        groups[label]=dict(weights=[str(x) for x in w],
                           raw=metrics(combination(mats[0],w),den),
                           length_centered=metrics(combination(mats[1],w),den))
    for label,k in [('maximin_raw',0),('maximin_centered',1)]:
        payoffs=[[scale(F(1,den),arr[s%len(arr)]) for s in range(30)] for arr in mats[k]]
        gs,adversary,value=equilibrium(payoffs)
        groups[label]=dict(weights=[str(w) for w in gs],
                           dual={s:str(p) for s,p in adversary},
                           optimum_minimum=scaled(value,1),
                           raw=metrics(combination(mats[0],gs),den),
                           length_centered=metrics(combination(mats[1],gs),den))
    # Fresh species envelope on each intersection: M0-M1+M2, no prime oracle
    # on the intersection. Marginals outside that set use measured true GPF masses.
    caps={}
    T0=sum_mask(prime_hist,lambda i:True)
    def X(e): return sum_mask(prime_hist,lambda j:j%e==0)
    for e in [6,10,15,30]:
        ps=[p for p in HEAD if e%p==0]
        bands=[sum_mask(h,lambda i:i%e==0) for h in features]
        cap=add(bands[0],scale(-1,bands[1]),bands[2])
        lower=add(bands[0],scale(-1,bands[1]))
        # Intersection cap using the individually known one-prime marginals.
        marg=[X(p) for p in ps]
        marginal_min=(min(u for u,v in marg),min(v for u,v in marg))
        ben=add(marginal_min,scale(-1,cap))
        scaled0=scaled(add(T0,scale(-F(2*N*TICK,PREC),logint(e))),den*e)
        caps[e]=dict(X_e=scaled(X(e),den),single_marginal_upper=scaled(marginal_min,den),
                     species_upper=scaled(cap,den),species_lower=scaled(lower,den),
                     cap_improvement=scaled(ben,den),zero_profile_center=scaled0,
                     exact_sfthree_excess=scaled(add(cap,scale(-1,X(e))),den))
        caps[e]["partial_LPF_credits"]={}
        for k,onset in enumerate(CREDITS):
            cr=sum_mask([tuple(row[5+k][1:]) for row in cells],lambda i:i%e==0)
            refined=add(cap,scale(-1,cr))
            item=dict(unique_sfthree_log_credit=scaled(cr,den),refined_X_upper=scaled(refined,den))
            if e==6:
                item["B6_lower"]=scaled(add(scale(-1,T0),scale(2,X(2)),scale(3,X(3)),scale(-6,refined)),den)
            caps[e]["partial_LPF_credits"][onset]=item
        facet=[X(e//p) for p in ps]
        facet_min=(min(a for a,b in facet),min(b for a,b in facet))
        caps[e]['proper_facet_upper']=scaled(facet_min,den)
        caps[e]['improvement_over_proper_facets']=scaled(add(facet_min,scale(-1,cap)),den)
        if e==6:
            caps[e]['B6_lower_if_only_intersection_uses_species_cap']=scaled(
                add(scale(-1,T0),scale(2,X(2)),scale(3,X(3)),scale(-6,cap)),den)
    # Transfer all three pairwise species ceilings into one physical receiver.
    # The 30-fold intersection occurs with positive coefficient, so Q>=0
    # provides a lower bound without measuring its repeated-triprime mass.
    wsmall=[F(7,12),F(1,4),F(1,10),F(1,15)]
    polys={e:sum(-w*(-1)**sum(e%p==0 for p in HEAD)*e
                 for w,d in zip(wsmall,MODES) if d%e==0)
           for e in (1,2,3,5,6,10,15,30)}
    assert all(polys[e]<0 for e in (6,10,15)) and polys[30]>0
    boxes={}
    for k,onset in enumerate((0,)+CREDITS):
        terms=[scale(polys[e],X(e)) for e in (1,2,3,5)]
        for e in (6,10,15,30):
            b=[sum_mask(h,lambda i:i%e==0) for h in features[:3]]
            if e==30:
                low=add(b[0],scale(-1,b[1]),scale(F(2,3),b[2]))
                # The actual X30 >= max(low,0).
                chosen=tuple(max(0,v) for v in low)
            else:
                chosen=add(b[0],scale(-1,b[1]),b[2])
                if k:
                    credit=sum_mask([tuple(row[4+k][1:]) for row in cells],lambda i:i%e==0)
                    chosen=add(chosen,scale(-1,credit))
            terms.append(scale(polys[e],chosen))
        boxes[onset]=scaled(add(*terms),den)
    return dict(fixed_rational_joint_species_lower=boxes,N=N,cofactor_classes=four,signed_B6_faces=face_logs,phase=groups,species_caps=caps,
                true_affine_minimum_rms={'raw':min_rms_bounds(mats[0],den),'length_centered':min_rms_bounds(mats[1],den)}),mats

def assemble(get_hist=histogram):
    for n in (16,27,64,128):
        assert brute(n)==ledger(n)
    rows=[]; arrays=[]
    for N in POINTS:
        row,mats=analyze(N,*get_hist(N))
        rows.append(row); arrays.append(mats)
    for label,idx in [('pooled_raw',0),('pooled_centered',1)]:
        pv=[sum(mvar(m[idx][k])/N**2 for N,m in zip(POINTS,arrays)) for k in range(4)]
        w=[(1/x)/sum(1/y for y in pv) for x in pv]
        for row,mats in zip(rows,arrays):
            row['phase'][label]=dict(weights=[str(x) for x in w],
                          raw=metrics(combination(mats[0],w),row['N']*TICK),
                          length_centered=metrics(combination(mats[1],w),row['N']*TICK))
    return dict(cutoff='beta=9/8, strict q^8 > N^9',columns=FACES,
                units='all paired endpoints are outward millionths of N; rms uses phase mean square, zero average. Legacy raw log score carries minus its jump, with drift constant omitted.',
                profile=[model(w) for w in [6,30,210]], rows=rows)

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--write',action='store_true')
    a=p.parse_args()
    actual=assemble()
    # JSON normalizes integer keys and tuples.
    encoded=json.dumps(actual,indent=2)+'\n'
    receipt=HERE/'tower.json'
    if a.write:
        receipt.write_text(encoded)
    else:
        assert receipt.read_text()==encoded
        print('Five physical shell towers, species caps, orthogonal affine comparisons and exact inverse profiles verified.')
