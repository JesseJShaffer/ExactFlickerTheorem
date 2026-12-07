#!/usr/bin/env python3
"""Retrospective source-only reconstructions, with archived receipts as comparators.
The complete source census is not an independently predictive all-N bound.
"""
from native_sets import *
from pathlib import Path
from fractions import Fraction
from bisect import bisect_right
import json, argparse, hashlib, zipfile, gzip, array, sys

HERE=Path(__file__).resolve().parent.parent
BASE=HERE/'historical_inputs'

def locate(v,stem=None):
    ds=[d for d in BASE.glob('Saito_v'+v+'_*') if list(d.glob('*/SAITO_V'+v.upper()+'_REPORT.md'))]
    if stem:ds=[d for d in ds if stem in d.name]
    if len(ds)!=1:raise ValueError((v,ds))
    return next(iter(ds[0].iterdir()))

def load(p):return json.loads(p.read_text())
def save(name,x):
    (HERE/'results').mkdir(exist_ok=True)
    (HERE/'results'/f'{name}.json').write_text(json.dumps(x,indent=2,sort_keys=True)+'\n')

def species():
    r15=load(locate('15')/'ceiling_pven/receipt.json');ref15={r['N']:r for r in r15['rows']};early=[]
    for N in (64,128,256,512,1024,2048,4096,8192,16384,32768):
        for W in (1,2,6,30):
            m=mixed_offer_partition(N,W)
            if W==1:
                old=ref15[N];assert m['prime']==old['P'] and m['smooth']==old['smooth_count'] and m['mixed']==old['mixed_count'];assert m['exact_mixed_slices']==[tuple(z) for z in old['nonzero_mixed_slices']]
                m['v15_common_global_floor']=old['families']['GlobalSpec']['common_lower'];m['v15_common_dyadic_floor']=old['families']['Dyad5Spec']['common_lower'];m['v15_exact_group_floor']=old['families']['GlobalSpec']['exact_group_lower']
            if N<=512 and W in (1,2,6):
                keys,cap,rows=smooth_profiles(N,W);assert rows==m['smooth'];assert set(cap)<=keys
                m['T2_profiles']=len(keys);m['physical_smooth_profiles']=len(cap);m['off_shell_profiles']=len(keys-set(cap));m['max_smooth_capacity']=max(cap.values(),default=0);m['mixed_multiplier_clones']=sum(d in keys and d not in cap for d,_ in m['exact_mixed_slices']);m['mixed_multiplier_profile_collisions']=sum(d in cap for d,_ in m['exact_mixed_slices'])
            early.append(m)
        print('species',N,flush=True)
    save('shell_species',early)

def packing():
    # Earlier first-cover / M=1 cap. All seven wheels; compare v20's exact
    # opened rail counts. Partial masks retain raw late debit, not exact union.
    r20=load(locate('20')/'receipts/w2_factorial6_packing.json');packing=[]
    for N in (16384,32768,65536,131072,262144):
        l,b,fac,res=factor_shell(N);ps=primes(N)
        for W in (2,6,30,210,2310,30030,510510):
            pW=wheel_factors(W);C=set();ranks=[];first=Counter();raw=Counter();ch=Counter()
            for i,(fs,u) in enumerate(zip(fac,res)):
                x=l+i
                if any(x%p==0 for p in pW):continue
                C.add(x);qs=[p for p,e in fs];ranks.append((x,qs));
                if qs:first[qs[0]]+=1
                else:ch[x%4]+=1
                for q in qs:raw[q]+=1
            rec=dict(N=N,W=W,goal=len(C),exact_debit=sum(first.values()),raw_debit=sum(raw.values()),exact_prime=len(C)-sum(first.values()),chiral=[ch[1],ch[3]],overlap_credit=sum(raw.values())-sum(first.values()),legacy_M1_floor=0)
            assert rec['chiral']==r20['physical_counts'][str(N)]
            for head in sorted({isqrt(N),2*isqrt(N),iroot((N+1)**2-1,3)}):
                R=[(x,qs) for x,qs in ranks if not qs or qs[0]>head];tail=sum(len(qs) for _,qs in R);unique=sum(bool(qs) for _,qs in R)
                rec.setdefault('head_masks',[]).append(dict(head=head,R=len(R),raw_tail=tail,distinct_tail=unique,raw_floor=len(R)-tail,union_floor=len(R)-unique))
            assert len(C)==sum(first.values())+sum(ch.values());packing.append(rec)
        print('packing',N,flush=True)
    save('owner_packing',packing)

def twins():
    r22=load(locate('22','Stage1')/'receipts/twin.json');tw=[]
    for g in r22['growing_windows']:
        lo,hi,W=g['lo'],g['hi'],g['W'];ps=primes(isqrt(hi+2));wheel=wheel_factors(W)
        C={x for x in range(lo+(5-lo)%6,hi+1,6) if all(x%p and (x+2)%p for p in wheel)};left=set();right=set();raw=0;events=Counter();groups=[]
        for p in ps:
            if W%p==0:continue
            A=C.intersection(ray(lo,hi+1,p));B=C.intersection(x-2 for x in ray(lo+2,hi+3,p));D=A|B
            groups.append(D);raw+=len(D);left|=A;right|=B;events.update(D)
        used=set();tail=sum(events.values());first=None
        for i,D in enumerate(groups):
            margin=len(C)-len(used)-tail
            if margin>0 and first is None:first=(i,margin)
            new=D-used
            for x in new:tail-=events[x]
            used|=D
        U=left|right;assert U==used
        old=g['independent_finite_loss_cap'];assert len(C)==old['seat_count'];assert raw==old['raw_debit']
        if first:assert first==(old['first_strict_or_terminal']['earliest_sources_used'],old['first_strict_or_terminal']['margin'])
        tw.append(dict(W=W,lo=lo,hi=hi,carrier=len(C),raw_debit=raw,left_debit=len(left),right_debit=len(right),cross_credit=len(left&right),first_strict=first,old_floor=max(0,old['first_strict_or_terminal']['margin']),exact_floor=len(C-U),distinct_debit=len(U)))
    save('v22_twin',tw)

def gold():
    v23=load(locate('23')/'w1/RESULTS.json');gold=[]
    for E in (720,30034,518400,9699690):
        x=v23['rows'][str(E)];y=x['y'];B=x['cofactor_head'];A=x['nested_A'];ps=primes(E//2+1);bank=set(ps);small=ps[:bisect_right(ps,y)];smallB=ps[:bisect_right(ps,B)]
        C={p for p in ps if 3<=p<=E//2 and all((E-p)%q for q in small)};T={p for p in C if p>=A};candidates=Counter();pure=set();squares=set()
        for q in ps[bisect_right(ps,y):bisect_right(ps,isqrt(E-3))]:
            l=max(q+1,(E-E//2+q-1)//q);l+=l%2==0
            for t in range(l,(E-3)//q+1,2):
                p=E-q*t
                if p not in T or t%q==0:continue
                if t in bank:pure.add(p)
                if all(t%f or t==f for f in smallB):candidates[p]+=1
            p=E-q*q
            if p in T:squares.add(p)
        assert pure<=set(candidates);old=x['counts']['positive_tail'];assert len(T)==old['N_y'] and len(pure)==old['pure_P2'] and len(squares)==old['SQ-A'];assert len(set(candidates)-pure)==old['retained_Omega3_unique'];assert sum(candidates.values())-len(pure)==old['retained_Omega3_owner_incidences']
        scale=1<<80
        def weight(s):
            lo=sum((4 if p%4==1 else 1)*scale//(p*p) for p in s);err=len(s);return lo,lo+err
        def ratio(s):
            lo,hi=weight(s);dlo,dhi=weight(T);return [str(Fraction(lo,dhi)),str(Fraction(hi,dlo))]
        gold.append(dict(E=E,A=A,y=y,B=B,donors=len(T),raw_offer=sum(candidates.values()),union_offer=len(candidates),pure_P2=len(pure),false_unique=len(set(candidates)-pure),false_incidences=sum(candidates.values())-len(pure),square_count=len(squares),union_ratio=ratio(candidates),pure_ratio=ratio(pure)))
        print('gold',E,flush=True)
    save('v23_goldbach',gold)

def wave():
    ww=[];Nset={1024,4096,16384,65536,100000,262144,1000000,109735,108725,101222,101301,510285,510545,846564,133364}
    for N in sorted(Nset):
        pbank=primes(N);c=N*(N+1);wall=N*N+1;top=(N+1)**2;W,head,np=growing_primorial(N);L=[min(2*N,4*isqrt(N)+1),iroot(N*N,3),iroot(N**3,4),iroot(N**7,8),W]
        for i,w in enumerate(L):
            a0=max(wall,c-w//2) if i<4 else ((wall+W-1)//W)*W;b=min(top,a0+w);w=b-a0
            R=set(range(a0,b));medium=min(w,N)
            for p in pbank[:bisect_right(pbank,medium)]:R.difference_update(ray(a0,b,p))
            raw=Counter();unions={h:set()for h in (min(97,w),min(251,w),min(997,w),min(iroot(N,4),w))};tail=set();known=set();hidden_count=0;last=set(pbank[-16:]);allhits=0
            prefixes={h:pbank[:bisect_right(pbank,h)] for h in unions}
            for p in pbank[bisect_right(pbank,medium):]:
                first=a0+(-a0)%p
                if p in last:hidden_count+=1
                if first>=b:continue
                u=first//p;assert p*p<=first
                for h in unions:
                    if all(u%q for q in prefixes[h]):raw[h]+=1;unions[h].add(first)
                if first in R:
                    tail.add(first);allhits+=1
                    if p not in last:known.add(first)
            P=R-tail;assert all(R&U==tail for U in unions.values())
            rec=dict(N=N,window=i,a=a0,L=w,R=len(R),actual_masked=len(P),raw_masked_debit=allhits,distinct_masked_debit=len(tail),head_rows=[dict(head=h,raw=raw[h],union=len(U),off_carrier=len(U-R),raw_floor=len(R)-raw[h],union_floor=len(R)-len(U))for h,U in sorted(unions.items())],hidden_last_16_floor=max(0,len(R)-len(known)-hidden_count))
            ww.append(rec)
        print('waves',N,flush=True)
    save('v25_wave',ww)
    save('growing_anchor',[dict(N=n,anchor=growing_primorial(n)[0],head=growing_primorial(n)[1],next_prime=growing_primorial(n)[2]) for n in (1000000,9699689,9699690,10000000,223092870,6469693230,200560490130)])

def ranks():
    assert all(rank_shadow(r)==int(r>0) for r in range(1001))
    for a in range(40):
        for b in range(40):
            for d,den in ((5,9),(7,16)):
                f=joint_g(a,b,d);z=int(a==b==0);debit=den*z-f;assert debit>=0
    save('rank_checks',{'single_ranks_checked':1001,'bilateral_pairs_checked':1600,'degrees':[5,7], 'note':'finite diagnostics; exact first-hit set identity has no rank restriction'})
if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('--sources',type=Path,default=BASE);ap.add_argument('sections',nargs='*',default=['species','packing','twins','gold','wave','ranks']);a=ap.parse_args();BASE=a.sources
    for section in a.sections:globals()[section]()
