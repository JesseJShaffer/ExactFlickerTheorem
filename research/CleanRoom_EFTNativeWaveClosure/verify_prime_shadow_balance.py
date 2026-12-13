#!/usr/bin/env python3
"""Keep the signed quintet, its physical masks, and both prime terminal banks together."""
from bisect import bisect_right
from collections import Counter,defaultdict
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations
from math import comb,isqrt,prod
from pathlib import Path
import json

from verify_mask_boundary import mask,phi,subsets,price,ceiling,slope_loss,logarithms
from verify_all_lane_cofactor_capacity import source_bank
from probe_native_wave_turnover import profile,pulse,exact_species
from verify_coupled_middle_modulus import proper_flicker_rows
from verify_newton_prefix_transfer import grid
from verify_paired_frontier_progress import anchor_for_shell
from verify_reciprocal_depth_moment import SHELLS,SCALE
from verify_reciprocal_least_pair_balance import paired_faces
from verify_rotor_extended_pairs import profile_from_flicker
from verify_stationary_shift_frontier import shift_axes,convolve_shifts
from verify_smoothed_shadow_pairing import log_ratio
from verify_triprime_transfer import ticks
from verify_vaughan_factor_axes import cutoff
from verify_tiered_interval import clipped
from verify_near_source_phase import root_floor
from verify_vaughan_first_owner_sign import signed_divisors

HERE=Path(__file__).resolve().parent

def read(name):
    obj=json.loads((HERE/(name+'_receipt.json')).read_text())
    assert obj['all_checks_ok'] and obj['native_operator_receipts']
    return obj

def two(cfg,p,r,stats):
    P,F,G,w=mask(cfg)
    S=frozenset((p,r))
    assert len(S)==2 and S<=P
    terms=Counter()
    for d in F:
        if d&S:
            continue
        a,b,c=(int((d|s) in F) for s in ({p},{r},S))
        assert c<=min(a,b)
        terms[1-a-b+c]+=Q(1,phi(d))
    u=p*r
    amp=(terms[1]-terms[-1])/G
    assert amp==sum(v for d,v in w.items() if pulse(prod(d),u))
    assert amp==sum(Q(1-2*(len(d&S)%2),phi(d-S)) for d in F)/G
    single=sum(w[d] for d in F if d<={p})+sum(w[d] for d in F if d<={r})-1
    assert amp==single+w.get(S,0)
    assert -1<=amp<=1
    stats['two_sign_'+str(int(amp>0)-int(amp<0))]+=1
    stats['two_opposing']+=int(bool(terms[1] and terms[-1]))
    return amp

def synthetic():
    cnt=Counter()
    for cfg in ((1,1,1,1,7),(2,1,1,1,7),(3,1,1,1,7),(7,1,1,1,11),(7,3,2,2,11),
                (13,4,2,2,13),(19,4,2,2,17),(27,5,2,2,19)):
        P,F,G,w=mask(cfg)
        for p,r in combinations(sorted(P),2):
            two(cfg,p,r,cnt)
        for S in subsets(P):
            A=sum(v for s,v in w.items() if s<=S)
            oversized={p for p in S if p>max(cfg[0],cfg[1]*cfg[1])}
            assert A==sum(v for s,v in w.items() if s<=S-oversized)
            if S==oversized:
                assert A==1
            cnt['masked_supports']+=1
    assert min(cnt['two_sign_'+str(k)] for k in [-1,0,1])>0
    for N in [*range(1,2049),*((1<<2000)+delta for delta in (-1,0,1))]:
        T8=root_floor(N,8)
        R=isqrt(N)
        Y=N//(R+1)
        assert prod([T8]*8)<=N<prod([T8+1]*8)
        assert Y<=R and Y*Y<=N and Y<prod([T8+1]*4)
        cnt['cubic_cut_controls']+=1
    # A forced four-small-label loss after a nonempty prefilter.
    for z in (1,11,11*13,11*13*17,11*13*17*19,11*11*13*17*19):
        c=1000003
        u=c*z
        f=profile(u,source_bank(isqrt(u)))
        assert f[-1]==(c,1) and u//c==z
        for T in (1,7,11):
            trial(u,f,c-1,z,T,cnt)
    return cnt

def trial(u,f,R,Y,T,stats):
    # The cofactor prime test is only an independent control.
    # Producer reads the remaining product after withdrawing all low powers.
    assert 1<=R<u and Y<=R and u//(R+1)<=Y
    rem=u
    S=[]
    for p,e in f:
        if p<=Y:
            S.append(p)
        if p<=R:
            for _ in range(e):
                assert pulse(p,rem)
                rem//=p
    assert rem==prod(p for p,e in f if p>R for _ in range(e))
    assert rem*prod(p for p,e in f if p<=R for _ in range(e))==u
    if rem==1:
        assert len(f)>1 or f[0][1]>1
        return 1,(0,0,0,0)
    z=u//rem
    assert (rem,1)==f[-1] and z<=Y and prod(S)<=z
    assert (z==1)==(not S)==(f==[(u,1)])
    h=len(S)
    gate=int(not any(p<=T for p in S))
    vals=[]
    for d in (1,3):
        a=sum((1-2*(i%2))*comb(h,i) for i in range(d+1))
        assert a==(1 if h==0 else -comb(h-1,d))
        assert a<=a*gate<=int(z==1)
        if a*gate<0:
            assert (T+1 if T<Y else Y+1)<=min(S)
            assert prod([T+1]*(d+1))<=prod(S)<=Y
            stats['negative_d'+str(d)]+=1
        vals.extend((a,a*gate))
    return rem,tuple(vals)

@lru_cache(maxsize=None)
def logs(p):
    return log_ratio(p,1)

def measure(table,den):
    lo=hi=0
    for p,v in table.items():
        a,b=logs(p)
        lo+=min(v*a,v*b)
        hi+=max(v*a,v*b)
    return [lo//den,-(-hi//den)]

def boundary(N,W,x,sub,K,u,f,full,cuts,wt,mult,amounts,stats,examples,chosen):
    B=isqrt(u)
    L=[p for p,e in f if p<=B]
    short=[(b,z) for b,z in signed_divisors(L) if b<=B]
    eta=sum(z for b,z in short)
    alt=eta*sum(e*p for p,e in f)
    sf=all(e==1 for p,e in f)
    for p,e in f:
        if p>B:
            continue
        raw=0
        stats['raw_depth_terms']+=len(short)*e
        for b,z in short:
            if p*b<=B or pulse(p,b):
                continue
            raw+=z
            t,r,v,rem=grid(x,W,K*b*p)
            assert rem==0 and v<=B and b*p*v==u and B<p*v
            d=v
            for _ in range(e-1):
                assert pulse(p,d)
                d//=p
            assert not pulse(p,d)
            stats['edge_terms']+=1
            if sf:
                assert (v,z*(2*(len(f)%2)-1)) in short
                stats['mirror_terms']+=1
            else:
                stats['repeat_depth_terms']+=int(e>1)
                if e>1:
                    examples.setdefault('repeated_edge',dict(x=x,K=K,u=u,p=p,e=e,b=b,grid=[t,r,v,rem]))
        assert raw==eta
        alt-=raw*e*p
    assert alt==(u if f==[(u,1)] else 0)
    stats['boundary_rows']+=1
    if not all(e==1 for p,e in full):
        return
    stats['squarefree_bank_rows']+=1
    if len(f)%2==0 or (len(L)<len(f) and len(f)>1):
        assert eta==0
    if not eta:
        return
    amounts['boundary_main'][u]+=mult*eta
    if len(f)==1:
        return
    assert len(L)==len(f) and len(f)%2==1
    amounts['boundary_correction'][u]-=mult*eta
    if len(f)>3:
        tag='higher_debit' if eta>0 else 'higher_credit'
        amounts['boundary_'+tag][u]+=mult*abs(eta)
        return
    assert eta==-2
    amounts['boundary_three'][u]+=2*mult
    if len(sub)!=2:
        return
    q,r=sub
    S=[p for p,e in full]
    k=sum(r*p<=N for p in L)
    F=clipped(S,N)
    assert all(q*p<=N for p in L) and F==2*(k-1)
    stats['quintet_k'+str(k)]+=1
    if k<2:
        return
    assert q>cuts[80] and 360*2*mult*logs(u)[0]>=359*wt*logs(x)[1]
    if x in chosen or S[0]<=cuts[54] or S[0]>cuts[380] or S[1]>cuts[480]:
        return
    if S[0]<=cuts[80] and S[1]>cuts[200]:
        return
    if any(cuts[380]<p and p*t<=cuts[860] for p,t in combinations(S,2)):
        return
    chosen.add(x)
    stats['selected_k'+str(k)]+=1
    A=prod(p for p in S if p>cuts[80])
    amounts['selected_debit_k'+str(k)][A]+=Q(wt*F,4)
    amounts['selected_edge_k'+str(k)][u]+=2*mult
    examples.setdefault('selected_k'+str(k),dict(x=x,K=K,u=u,sub=sub,labels=L,F=F,A=A,
        grid=grid(x,W,K),edge_grid=grid(x,W,K*L[0]*L[1]),B=B))

def frame(N,bank,idx):
    W,H,_,ruler,_=anchor_for_shell(N)
    pref=[0]
    for w in convolve_shifts(shift_axes(N,H,ruler[0])):
        pref.append(pref[-1]+w)
    den=H*pref[-1]
    T=profile(W,bank)[-1][0]
    U=N*(N+2)
    T8=cutoff(N,Q(1,8))
    old=read('mask_boundary')['frames'][idx]
    jold=read('joint_wave_budget')['frames'][idx]
    top=read('triprime_transfer')['frames'][idx]['prime_payment_ticks']
    bottom=read('successor_weight')['measured'][idx]['successor_prime_ticks']
    assert old['N']==N==jold['N'] and jold['H']==H
    th=ticks(N)
    cuts={x:cutoff(N,Q(x,1000)) for x in (54,80,200,215,380,480,560,860,995,1002,3952)}
    _,ex=logarithms(N)
    _,ex1=logarithms(N+1)
    def axis(i):
        lo,hi=ex(i)
        assert 50000*lo//1==50000*hi//1
        return 50000*lo//1
    def floor_at(t):
        i=1
        while ex(i+1)[1]<=t:
            i+=1
        assert ex(i)[1]<=t<ex(i+1)[0]
        return i
    def prices(i,j):
        (a,b),(c,d)=([50*e-20 for e in ex1(p)] for p in (i,j))
        assert (a+1)*10//1==(b+1)*10//1 and (c+1)*10//1==(d+1)*10//1
        return price(b,d,5),price(a,c,5)
    stats=Counter()
    examples={}
    paid=set()
    chosen=set()
    amounts=defaultdict(Counter)
    for x,S in proper_flicker_rows(N,bank).items():
        if len(S)<2:
            continue
        h=x-N*N
        wt=pref[min(h,len(pref)-1)]-pref[min(max(0,h-H),len(pref)-1)]
        if not wt:
            continue
        if len(S)==5 and prod(S)==x and cuts[80]<S[0]<=cuts[215] and S[1]<=cuts[480]:
            q,r,a,b,p=S
            flags=int(q*a*b>N>=a*b)+int(q*r*b>N)+int(q*r*a>N)-int(r*a*b<=N)
            f=clipped(S,N)
            assert f==2*flags==sum(t[-1] for t in paired_faces(N,S))
            if f:
                tag='positive' if f>0 else 'negative'
                stats['signed_'+tag]+=1
                amounts[tag][x]+=wt*f
                if (q,r)==(3,7):
                    amounts['mixed_'+tag][x]+=wt*f
            if f>0:
                assert N<q*a*b
                hits={'one':[Q(0),Q(0)],'two':[Q(0),Q(0)]}
                for i,j in combinations(S[1:],2):
                    m=i*j
                    if i<=cuts[380] or m>cuts[860]:
                        continue
                    lo,hi=prices(i,j)
                    t=Q(axis(i)+axis(j),50000)
                    cfg=(floor_at(ceiling-t-Q(2,50000)),floor_at((t-slope_loss)/4),1,1,cuts[215])
                    B,R=cfg[:2]
                    assert m*max(B,R*R)<=N and i>cuts[215]
                    P,F,G,weights=mask(cfg)
                    u=x//m
                    strikes={l for l in P if pulse(m*l,x)}
                    assert strikes=={l for l in P if pulse(l,u)}
                    assert grid(x,W,m)==[x//W,x%W,u,0]
                    amp=sum(z for d,z in weights.items() if pulse(prod(d),u))
                    tag='two' if r<=cuts[215] else 'one'
                    if tag=='two':
                        assert strikes=={q,r} and m>=a*b and m*q>N
                        assert f==2 and amp==two(cfg,q,r,stats)==1
                    else:
                        assert strikes=={q}
                    if m*q>N:
                        assert amp==1
                    if not hi:
                        stats[tag+'_zero_price']+=1
                        continue
                    assert profile(x,bank)==[(l,1) for l in S]
                    stats[tag+'_priced']+=1
                    stats[tag+'_unit_by_gate']+=int(q*m>N)
                    for e,w in enumerate((lo,hi)):
                        hits[tag][e]+=Q(3,5)*w*amp*amp
                    examples.setdefault(tag,dict(x=x,labels=S,m=m,grid=grid(x,W,m),
                        strike_grids=[grid(x,W,m*l) for l in sorted(strikes)],
                        cfg=cfg,price=[str(lo),str(hi)],amplitude=str(amp),f=f))
                for tag,vs in hits.items():
                    if vs[1]:
                        stats[tag+'_credited_rows']+=1
                        for e,w in enumerate(vs):
                            amounts[tag+str(e)][x]+=wt*min(f,w)
        full=None
        for size in (2,4):
            for sub in combinations(S,size):
                q,r=sub[:2]
                K=prod(sub)
                if size==2:
                    if not (cuts[54]<q<=cuts[560] and N<K and K*r<=N*N and K*K*K*q<=cuts[3952]):
                        continue
                elif not (cuts[80]<q<=cuts[200] and K//q<=cuts[995] and K>cuts[1002]):
                    continue
                if full is None:
                    full=profile_from_flicker(x,S)
                u=x//K
                f=[(p,e-int(p in sub)) for p,e in full if e>int(p in sub)]
                assert grid(x,W,K)[2:]==[u,0] and sub[-1]<u<=N
                i=1000+bisect_right(th,K)-1
                assert 1000<=i<1280
                mult=Q(wt*1000,2000-i)
                if q<=cuts[80]:
                    mult*=Q(24,25)
                lab=str(size+1)
                stats['K'+lab]+=1
                if stats['K'+lab]%211==0:
                    assert f==profile(u,bank)
                    stats['profile_controls']+=1
                V=U//K
                R=max(sub[-1],isqrt(V))
                Y=V//(R+1)
                assert T<u and u<=V and R<u and Y<=R
                if size==2:
                    assert R==r and Y<q
                boundary(N,W,x,sub,K,u,f,full,cuts,wt,mult,amounts,stats,examples,chosen)
                rem,vals=trial(u,f,R,Y,T,stats)
                assert Y*Y<=V<=N<prod([T8+1]*8) and Y<prod([T8+1]*4)
                gated=vals[2] if all(p>T8 for p,e in f if p<=Y) else 0
                assert gated==int(f==[(u,1)])
                stats['forced_cubic']+=1
                if rem==1:
                    stats['no_late_'+lab]+=1
                    continue
                if len(f)==1:
                    assert x not in paid
                    paid.add(x)
                    amounts[lab+'_terminal'][rem]+=mult
                for val,key in zip(vals,('linear','wave_linear','cubic','wave_cubic'),strict=True):
                    if val:
                        amounts[lab+'_'+key][rem]+=mult*val
                    if val<0:
                        stats[lab+'_'+key+'_loss']+=1
                        examples.setdefault(lab+'_'+key,dict(x=x,K=K,u=u,grid=grid(x,W,K),V=V,R=R,Y=Y,
                            T=T,profile=f,late=rem,z=u//rem,score=val,species=exact_species(f)))
                if stats['K'+lab]%157==0:
                    assert grid(x,W,K*rem)[2:]==[u//rem,0]
                    assert all(pulse(K*p,x) for p,e in f)
    values={key:measure(v,den) for key,v in amounts.items()}
    diff=amounts['boundary_main'].copy()
    diff.update(amounts['boundary_correction'])
    diff.subtract(amounts['3_terminal'])
    diff.subtract(amounts['5_terminal'])
    assert all(t==0 for t in diff.values())
    for key,expect in (('3_terminal',top),('5_terminal',bottom)):
        val=values[key]
        assert val[0]<=expect[1] and expect[0]<=val[1]
    two_mass=[values.get('two'+str(j),[0,0])[j] for j in (0,1)]
    joint={}
    baseline={}
    for key in ('linear','wave_linear','cubic','wave_cubic','terminal'):
        out=[]
        no_strikes=[]
        for j in (0,1):
            h=values['3_'+key][j]+values['5_'+key][j]
            residual=jold['direct_ticks']['outside'][1-j]-old['actual'][j]-two_mass[j]
            out.append((4*h-residual+j*3)//4)
            no_strikes.append((4*h-jold['direct_ticks']['outside'][1-j]+j*3)//4)
        joint[key]=out
        baseline[key]=no_strikes
    return dict(N=N,W=W,H=H,T=T,T8=T8,ruler=ruler,stats=stats,examples=examples,
                amounts=values,actual_two=two_mass,joint_with_finite_strikes=joint,
                joint_without_strikes=baseline)

def targeted(N):
    # This shell targets positive two-strike placements only. Its complete
    # signed balance is not included in the three full-shell comparisons.
    from verify_stationary_shift_frontier import address_weight
    W,H,_,ruler,_=anchor_for_shell(N)
    axes=shift_axes(N,H,ruler[0])
    caps={i:cutoff(N,Q(i,1000)) for i in (80,215,380,400,480,860)}
    bank=source_bank(caps[480])
    heads=[p for p in bank if caps[80]<p<=caps[215]]
    upper=[p for p in bank if caps[380]<p]
    U=N*(N+2)
    _,ex=logarithms(N)
    _,ex1=logarithms(N+1)
    def tick(p):
        l,h=ex(p)
        assert l*50000//1==h*50000//1
        return l*50000//1
    def floor_at(y):
        j=1
        while ex(j+1)[1]<=y:
            j+=1
        assert ex(j)[1]<=y<ex(j+1)[0]
        return j
    all_primes=source_bank(N)
    checks=Counter()
    vals=[Counter(),Counter()]
    example=None
    for a,b in combinations(upper,2):
        m=a*b
        if m>caps[860]:
            continue
        for q,r in combinations(heads,2):
            if q*m<=N:
                continue
            K=q*r*m
            for p in range(N*N//K+1,U//K+1):
                assert b<p<=N and isqrt(p)<=bank[-1]
                if profile(p,bank)!=[(p,1)]:
                    continue
                S=[q,r,a,b,p]
                x=K*p
                w=address_weight(x,N*N,H,axes)
                assert profile(x,all_primes)==[(l,1) for l in S]
                assert clipped(S,N)==sum(t[-1] for t in paired_faces(N,S))==2
                assert grid(x,W,m)[2:]==[q*r*p,0]
                t=Q(tick(a)+tick(b),50000)
                cfg=(floor_at(ceiling-t-Q(2,50000)),floor_at((t-slope_loss)/4),1,1,caps[215])
                assert m*max(cfg[0],cfg[1]*cfg[1])<=N
                assert {l for l in mask(cfg)[0] if pulse(m*l,x)}=={q,r}
                assert two(cfg,q,r,checks)==1
                (l,h),(s,v)=([50*y-20 for y in ex1(i)] for i in (a,b))
                assert (l+1)*10//1==(h+1)*10//1 and (s+1)*10//1==(v+1)*10//1
                hs=price(h,v,5),price(l,s,5)
                checks['two_eligible']+=1
                checks['two_paid']+=int(hs[0]>0 and w>0)
                if b<=caps[400]:
                    assert hs[0]>=1
                    checks['two_below_center']+=1
                    if example is None:
                        example=dict(x=x,labels=S,M=m,grid=grid(x,W,m),pulses=[grid(x,W,m*l) for l in (q,r)],
                            cfg=cfg,price=list(map(str,hs)),mass=str(Q(w,prod(axes))))
                for i,price_i in enumerate(hs):
                    vals[i][x]+=w*min(2,price_i*Q(3,5))
    return dict(N=N,W=W,H=H,stats=checks,ruler=ruler,sample=example,
        mass=[measure(t,prod(axes)*H)[i] for i,t in enumerate(vals)])


def main():
    cnt=synthetic()
    target=targeted(887740)
    cnt.update(target["stats"])
    print(target,flush=True)
    bank=source_bank(max(SHELLS))
    frames=[]
    for idx,N in enumerate(SHELLS):
        row=frame(N,bank,idx)
        print(N,row['stats'],row['joint_with_finite_strikes'],flush=True)
        frames.append(row)
        cnt.update(row['stats'])
    data=dict(all_checks_ok=True,native_operator_receipts=cnt,frames=frames,scale=SCALE,targeted=target)
    (HERE/'prime_shadow_balance_receipt.json').write_text(json.dumps(data,sort_keys=True,indent=2)+'\n')

if __name__=='__main__':
    main()
